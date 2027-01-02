//! Request budgets for RDF preparation and build, SPARQL, SHACL and Pack delivery.
use super::{BoundRequest, OntologyEngine, publication};
use crate::query::request::Execution;
use anyhow::Result;
use ontokiln_compiler::v4::{self as compiler, PreparedSources, Source};
use ontokiln_compiler::v4_materialize::{Materialization, Rule};
use ontokiln_pack::v4::{PackV4, SaveCheckpoint, View};
use ontokiln_reasoner::parameters::{Parameter, ValuesTable};
use ontokiln_reasoner::v4::controlled::Execution as Scope;
pub use ontokiln_reasoner::v4::controlled::{
    CancellationToken, Options, Report, Response, RuntimeLimit, RuntimeOptions, RuntimeReport,
    RuntimeResponse, StageMetrics, Status,
};
use spargebra::{Query, algebra::GraphPattern, term::GroundTerm};
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;
use std::time::Instant;

pub struct PrepareResponse {
    /// Complete frozen sources, available only after a successful preparation.
    pub prepared: Option<PreparedSources>,
    pub status: Status,
    pub elapsed_ms: f64,
    pub error: Option<String>,
}

#[derive(Debug)]
struct SourceStopped(Status);

impl std::fmt::Display for SourceStopped {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "RDF source operation stopped: {:?}", self.0)
    }
}

impl std::error::Error for SourceStopped {}

fn check_source_request(start: Instant, options: &Options) -> Result<()> {
    if options.cancellation.is_cancelled() {
        return Err(SourceStopped(Status::Cancelled).into());
    }
    if options
        .timeout
        .is_some_and(|limit| start.elapsed() >= limit)
    {
        return Err(SourceStopped(Status::TimedOut).into());
    }
    Ok(())
}

/// Freeze and parse sources under a single cancellation token and timeout.
/// Later normalization, materialization and Pack construction are separate.
pub fn prepare_sources(sources: &[Source], options: &Options) -> PrepareResponse {
    let start = Instant::now();
    let outcome =
        compiler::prepare_sources_checked(sources, &|| check_source_request(start, options));
    let (prepared, status, error) = match outcome {
        Ok(prepared) => (Some(prepared), Status::Complete, None),
        Err(error) => match error.downcast_ref::<SourceStopped>() {
            Some(stop) => (None, stop.0, None),
            None => (None, Status::Failed, Some(format!("{error:#}"))),
        },
    };
    PrepareResponse {
        prepared,
        status,
        elapsed_ms: start.elapsed().as_secs_f64() * 1000.,
        error,
    }
}

pub struct BuildResponse {
    /// Engine and statistics for a complete materialization.
    pub built: Option<(OntologyEngine, Materialization)>,
    pub status: Status,
    pub elapsed_ms: f64,
    pub error: Option<String>,
}

/// Build with one deadline and cancellation token from source preparation
/// through delivery of the Engine. Library sorts and saturation cooperate
/// at their boundaries; this is an in-process check, without forced preemption.
pub fn build(
    sources: &[Source],
    profile: &str,
    rules: &[Rule],
    options: &Options,
) -> BuildResponse {
    build_in_scope(options, |check| {
        let prepared = compiler::prepare_sources_checked(sources, check)?;
        prepared.build_checked(&[], profile, rules, check)
    })
}

/// Build from an already frozen prefix, including preparation of any suffix.
pub fn build_prepared(
    prepared: PreparedSources,
    additional_sources: &[Source],
    profile: &str,
    rules: &[Rule],
    options: &Options,
) -> BuildResponse {
    build_in_scope(options, |check| {
        prepared.build_checked(additional_sources, profile, rules, check)
    })
}

fn build_in_scope(
    options: &Options,
    compile: impl FnOnce(&(dyn Fn() -> Result<()> + Sync)) -> Result<(PackV4, Materialization)>,
) -> BuildResponse {
    let start = Instant::now();
    let check = || check_source_request(start, options);
    let outcome = compile(&check).and_then(|pack| {
        check()?;
        let built = publication::built(Ok(pack))?;
        check()?;
        Ok(built)
    });
    let (built, status, error) = match outcome {
        Ok(built) => (Some(built), Status::Complete, None),
        Err(error) => match error.downcast_ref::<SourceStopped>() {
            Some(stop) => (None, stop.0, None),
            None => (None, Status::Failed, Some(format!("{error:#}"))),
        },
    };
    BuildResponse {
        built,
        status,
        elapsed_ms: start.elapsed().as_secs_f64() * 1000.,
        error,
    }
}

#[derive(Debug, serde::Serialize)]
pub struct SaveReport {
    pub status: Status,
    /// The destination was installed even if later directory sync failed.
    pub installed: bool,
    pub elapsed_ms: f64,
    pub error: Option<String>,
}

/// Save the resident Pack under the request's cancellation, timeout and
/// output byte limits. The final check precedes atomic no-replace installation.
/// A published file still receives directory sync and its actual result.
pub fn save_pack(engine: &OntologyEngine, path: &Path, options: &Options) -> SaveReport {
    let start = Instant::now();
    let stop = Cell::new(None);
    let outcome = engine.pack().save_checked(path, &|checkpoint| {
        let status = if options.cancellation.is_cancelled() {
            Status::Cancelled
        } else if options
            .timeout
            .is_some_and(|limit| start.elapsed() >= limit)
        {
            Status::TimedOut
        } else if let SaveCheckpoint::OutputBytes(bytes) = checkpoint
            && options.max_output_bytes.is_some_and(|limit| bytes > limit)
        {
            Status::OutputBudgetExceeded
        } else {
            return Ok(());
        };
        stop.set(Some(status));
        anyhow::bail!("Pack save stopped")
    });
    let (status, error) = match (outcome.result, stop.get()) {
        (Ok(()), _) => (Status::Complete, None),
        (Err(_), Some(status)) => (status, None),
        (Err(error), None) => (Status::Failed, Some(format!("{error:#}"))),
    };
    SaveReport {
        status,
        installed: outcome.installed,
        elapsed_ms: start.elapsed().as_secs_f64() * 1000.,
        error,
    }
}

/// Validate one resident Pack and serialize the complete JSON report.
/// The query operator budgets apply to SHACL-SPARQL, including SPARQL
/// targets. Core and delegated validators use the shared stop checks.
pub fn validate(
    engine: &OntologyEngine,
    shapes: Option<&crate::rdf_graph::Graph>,
    selected_shapes: Option<&BTreeSet<String>>,
    focus_node: Option<&str>,
    max_depth: usize,
    options: &Options,
) -> Response {
    Scope::run(options, |scope| {
        validate_in_scope(
            engine,
            shapes,
            selected_shapes,
            focus_node,
            max_depth,
            scope,
        )
    })
}

/// Validate with additional native-stage and GROUP_CONCAT budget accounting.
pub fn validate_with_runtime_limits(
    engine: &OntologyEngine,
    shapes: Option<&crate::rdf_graph::Graph>,
    selected_shapes: Option<&BTreeSet<String>>,
    focus_node: Option<&str>,
    max_depth: usize,
    options: &RuntimeOptions,
) -> RuntimeResponse {
    Scope::run_with_limits(options, |scope| {
        validate_in_scope(
            engine,
            shapes,
            selected_shapes,
            focus_node,
            max_depth,
            scope,
        )
    })
}

fn validate_in_scope(
    engine: &OntologyEngine,
    shapes: Option<&crate::rdf_graph::Graph>,
    selected_shapes: Option<&BTreeSet<String>>,
    focus_node: Option<&str>,
    max_depth: usize,
    scope: &Scope<'_>,
) -> Result<Vec<u8>> {
    let report = engine.validate_in_scope::<crate::shacl::WireViolation>(
        shapes,
        selected_shapes,
        focus_node,
        max_depth,
        Some(scope),
    )?;
    scope.encode_json(&report)
}

pub fn query(engine: &OntologyEngine, text: &str, view: View, options: &Options) -> Response {
    Scope::run(options, |scope| query_in_scope(engine, text, view, scope))
}

/// Evaluate a resident query with optional additional runtime limits.
pub fn query_with_runtime_limits(
    engine: &OntologyEngine,
    text: &str,
    view: View,
    options: &RuntimeOptions,
) -> RuntimeResponse {
    Scope::run_with_limits(options, |scope| query_in_scope(engine, text, view, scope))
}

fn query_in_scope(
    engine: &OntologyEngine,
    text: &str,
    view: View,
    scope: &Scope<'_>,
) -> Result<Vec<u8>> {
    // The plain entry point treats all IRIs as data, including IRIs that
    // would be reserved parameter slots in query_bound.
    let parsed = crate::query::parse_local_query(text)?;
    scope.evaluate(&engine.reasoner, &parsed, view, &[])
}

pub fn query_bound(
    engine: &OntologyEngine,
    text: &str,
    view: View,
    parameters: &BTreeMap<String, Parameter>,
    rdf_bindings: &BTreeMap<String, String>,
    values: &[ValuesTable],
    options: &Options,
) -> Response {
    let request = bound_request(engine, text, view, parameters, rdf_bindings, values);
    Scope::run(options, |scope| Controlled { request, scope }.run())
}

/// Evaluate a bound resident query with optional additional runtime limits.
pub fn query_bound_with_runtime_limits(
    engine: &OntologyEngine,
    text: &str,
    view: View,
    parameters: &BTreeMap<String, Parameter>,
    rdf_bindings: &BTreeMap<String, String>,
    values: &[ValuesTable],
    options: &RuntimeOptions,
) -> RuntimeResponse {
    let request = bound_request(engine, text, view, parameters, rdf_bindings, values);
    Scope::run_with_limits(options, |scope| Controlled { request, scope }.run())
}

fn bound_request<'a>(
    engine: &'a OntologyEngine,
    text: &'a str,
    view: View,
    parameters: &'a BTreeMap<String, Parameter>,
    rdf_bindings: &'a BTreeMap<String, String>,
    values: &'a [ValuesTable],
) -> BoundRequest<'a> {
    BoundRequest {
        engine: &engine.reasoner,
        query: text,
        view,
        parameters,
        rdf_bindings,
        values,
        overlay: &[],
    }
}

/// The inputs mirror OntologyEngine::query_with_derived. A single Options
/// instance governs all derived assets and the final SELECT/ASK together.
pub struct DerivedRequest<'a> {
    pub query: &'a str,
    pub view: View,
    pub parameters: &'a BTreeMap<String, Parameter>,
    pub rdf_bindings: &'a BTreeMap<String, String>,
    pub values: &'a [ValuesTable],
    pub derived: super::DerivedOptions<'a>,
}

#[derive(Debug, serde::Serialize)]
pub struct DerivedStage {
    /// One-based position in DerivedOptions::queries.
    pub index: usize,
    pub complete: bool,
    /// Accepted visits include duplicates. No facts survive a failed request.
    pub intermediate_rows: u64,
    pub distinct_facts: usize,
    #[serde(flatten)]
    pub metrics: StageMetrics,
}

#[derive(Debug, serde::Serialize)]
pub struct DerivedReport {
    /// Request totals. The explanation, if present, is for the final query.
    #[serde(flatten)]
    pub total: Report,
    pub derived_stages: Vec<DerivedStage>,
    pub final_started: bool,
}

#[derive(Debug)]
pub struct DerivedResponse {
    pub answer: Option<Vec<u8>>,
    pub report: DerivedReport,
}

/// Only the synthetic first stage may receive these rows or write the
/// reserved predicate. A scenario without any rows has no privileged stage.
pub(crate) struct ScenarioInputs<'a> {
    pub(crate) predicate: &'a oxrdf::Term,
    pub(crate) rows: Option<Vec<Vec<Option<GroundTerm>>>>,
}

impl ScenarioInputs<'_> {
    pub(super) fn bind_stage(&mut self, query: &mut Query) -> Result<Option<&oxrdf::Term>> {
        let Some(rows) = self.rows.take() else {
            return Ok(Some(self.predicate));
        };
        let Query::Construct { pattern, .. } = query else {
            anyhow::bail!("expected scenario input stage");
        };
        // Spargebra projects the template variables over the VALUES block.
        let values = match pattern {
            GraphPattern::Project { inner, .. } => inner.as_mut(),
            other => other,
        };
        let GraphPattern::Values { bindings, .. } = values else {
            anyhow::bail!("expected scenario input table");
        };
        *bindings = rows;
        Ok(None)
    }
}

pub(super) struct Trace<'a> {
    pub(super) scope: &'a Scope<'a>,
    pub(super) stages: &'a mut Vec<DerivedStage>,
    pub(super) scenario: Option<ScenarioInputs<'a>>,
}

/// Execute one ordered, request-local chain. Only the final SELECT can be
/// truncated, and only when explicitly requested. All stages share a deadline.
pub fn query_with_derived(
    engine: &OntologyEngine,
    request: DerivedRequest<'_>,
    options: &Options,
) -> DerivedResponse {
    execute_chain(engine, request, options, None, None)
}

/// The derived chain result and its one request-wide runtime receipt.
#[derive(Debug)]
pub struct RuntimeDerivedResponse {
    pub response: DerivedResponse,
    pub runtime: RuntimeReport,
}

impl RuntimeDerivedResponse {
    pub fn total_work(&self) -> u128 {
        self.runtime.total_work(&self.response.report.total)
    }
}

/// Share runtime limits across all derived stages and the final query.
pub fn query_with_derived_with_runtime_limits(
    engine: &OntologyEngine,
    request: DerivedRequest<'_>,
    options: &RuntimeOptions,
) -> RuntimeDerivedResponse {
    let mut chain = Chain::default();
    let output = Scope::run_with_limits(options, |scope| chain.run(engine, request, None, scope));
    RuntimeDerivedResponse {
        response: chain.finish(output.response, None),
        runtime: output.runtime,
    }
}

/// Capture the ordered, distinct request facts only for analysis callers.
/// Stage boundaries follow DerivedStage::distinct_facts. Publish the overlay
/// only after successful completion.
pub(crate) fn execute_chain(
    engine: &OntologyEngine,
    request: DerivedRequest<'_>,
    options: &Options,
    scenario: Option<ScenarioInputs<'_>>,
    captured: Option<&mut Vec<[oxrdf::Term; 3]>>,
) -> DerivedResponse {
    let mut chain = Chain::default();
    let response = Scope::run(options, |scope| chain.run(engine, request, scenario, scope));
    chain.finish(response, captured)
}

#[derive(Default)]
struct Chain {
    overlay: Vec<[oxrdf::Term; 3]>,
    stages: Vec<DerivedStage>,
    final_started: bool,
}

impl Chain {
    fn run(
        &mut self,
        engine: &OntologyEngine,
        request: DerivedRequest<'_>,
        scenario: Option<ScenarioInputs<'_>>,
        scope: &Scope<'_>,
    ) -> Result<Vec<u8>> {
        self.overlay = engine.derive_overlay(
            request.view,
            request.parameters,
            request.rdf_bindings,
            request.values,
            request.derived,
            Some(Trace {
                scope,
                stages: &mut self.stages,
                scenario,
            }),
        )?;
        self.final_started = true;
        Controlled {
            request: BoundRequest {
                engine: &engine.reasoner,
                query: request.query,
                view: request.view,
                parameters: request.parameters,
                rdf_bindings: request.rdf_bindings,
                values: request.values,
                overlay: &self.overlay,
            },
            scope,
        }
        .run()
    }

    fn finish(
        self,
        response: Response,
        captured: Option<&mut Vec<[oxrdf::Term; 3]>>,
    ) -> DerivedResponse {
        if let Some(output) = captured
            && response.report.status == Status::Complete
        {
            *output = self.overlay;
        }
        DerivedResponse {
            answer: response.answer,
            report: DerivedReport {
                total: response.report,
                derived_stages: self.stages,
                final_started: self.final_started,
            },
        }
    }
}

struct Controlled<'a> {
    request: BoundRequest<'a>,
    scope: &'a Scope<'a>,
}

impl Controlled<'_> {
    fn run(&self) -> Result<Vec<u8>> {
        let query = self.request.prepare()?;
        let (query, columns) = if self.request.has_bindings() && BoundRequest::select(&query) {
            self.request.expose(query)?
        } else {
            (query, None)
        };
        let bindings = self.request.terms()?;
        let columns = columns
            .map(|names| {
                names
                    .into_iter()
                    .map(oxrdf::Variable::new)
                    .collect::<Result<Vec<_>, _>>()
            })
            .transpose()?;
        self.scope.evaluate_projected_overlay(
            self.request.engine,
            &query,
            self.request.view,
            &bindings,
            self.request.overlay,
            columns.as_deref(),
        )
    }
}
