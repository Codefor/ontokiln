//! Request budgets for RDF preparation and build, SPARQL, SHACL and Pack delivery.
use super::{BoundRequest, InitialTerms, OntologyEngine, publication};
use crate::query::request::{self, Execution};
use anyhow::Result;
use ontokiln_compiler::v4::{self as compiler, PreparedSources, Source};
use ontokiln_compiler::v4_materialize::{Materialization, Rule};
use ontokiln_pack::v4::{PackV4, SaveCheckpoint, View};
use ontokiln_reasoner::parameters::{Parameter, ValuesTable};
use ontokiln_reasoner::v4::controlled::Execution as Scope;
pub use ontokiln_reasoner::v4::controlled::{
    CancellationToken, Options, Report, Response, StageMetrics, Status,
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
        let report = engine.validate_in_scope::<crate::shacl::WireViolation>(
            shapes,
            selected_shapes,
            focus_node,
            max_depth,
            Some(scope),
        )?;
        scope.encode_json(&report)
    })
}

pub fn query(engine: &OntologyEngine, text: &str, view: View, options: &Options) -> Response {
    // The plain entry point treats all IRIs as data, including IRIs that
    // would be reserved parameter slots in query_bound.
    Scope::run(options, |scope| {
        crate::query::local_query(text)?;
        let parsed = spargebra::SparqlParser::new().parse_query(text)?;
        scope.evaluate(&engine.reasoner, &parsed, view, &[])
    })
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
    let request = BoundRequest {
        engine: &engine.reasoner,
        query: text,
        view,
        parameters,
        rdf_bindings,
        values,
        overlay: &[],
    };
    Scope::run(options, |scope| {
        request::run(&Controlled { request, scope })
    })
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

/// Capture the ordered, distinct request facts only for analysis callers.
/// Stage boundaries follow DerivedStage::distinct_facts. Never publish an
/// overlay from a failed, cancelled or truncated execution.
pub(crate) fn execute_chain(
    engine: &OntologyEngine,
    request: DerivedRequest<'_>,
    options: &Options,
    scenario: Option<ScenarioInputs<'_>>,
    captured: Option<&mut Vec<[oxrdf::Term; 3]>>,
) -> DerivedResponse {
    let mut overlay = Vec::new();
    let mut stages = Vec::new();
    let mut final_started = false;
    let response = Scope::run(options, |scope| {
        overlay = engine.derive_overlay(
            request.view,
            request.parameters,
            request.rdf_bindings,
            request.values,
            request.derived,
            Some(Trace {
                scope,
                stages: &mut stages,
                scenario,
            }),
        )?;
        final_started = true;
        request::run(&Controlled {
            request: BoundRequest {
                engine: &engine.reasoner,
                query: request.query,
                view: request.view,
                parameters: request.parameters,
                rdf_bindings: request.rdf_bindings,
                values: request.values,
                overlay: &overlay,
            },
            scope,
        })
    });
    if let Some(output) = captured
        && response.report.status == Status::Complete
    {
        *output = overlay;
    }
    DerivedResponse {
        answer: response.answer,
        report: DerivedReport {
            total: response.report,
            derived_stages: stages,
            final_started,
        },
    }
}

struct Controlled<'a> {
    request: BoundRequest<'a>,
    scope: &'a Scope<'a>,
}

// Delegate admission, binding and projection to the same adapter as query_bound.
impl Execution<Query, InitialTerms, Vec<String>, Vec<u8>, anyhow::Error> for Controlled<'_> {
    fn prepare(&self) -> Result<Query> {
        self.request.prepare()
    }
    fn has_bindings(&self) -> bool {
        self.request.has_bindings()
    }
    fn select(query: &Query) -> bool {
        BoundRequest::select(query)
    }
    fn expose(&self, query: Query) -> Result<(Query, Option<Vec<String>>)> {
        self.request.expose(query)
    }
    fn terms(&self) -> Result<InitialTerms> {
        self.request.terms()
    }
    fn execute(&self, query: Query, bindings: InitialTerms) -> Result<Vec<u8>> {
        self.scope.evaluate_overlay(
            self.request.engine,
            &query,
            self.request.view,
            &bindings,
            self.request.overlay,
        )
    }
    fn restrict(bytes: Vec<u8>, columns: Vec<String>) -> Result<Vec<u8>> {
        BoundRequest::restrict(bytes, columns)
    }
}
