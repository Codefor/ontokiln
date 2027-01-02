//! Experimental, request-local metering adapter for the existing Pack dataset.
use super::{Dataset, Encoded, EngineV4, delivery};
use anyhow::{Result, ensure};
use ontokiln_pack::v4::View;
use oxrdf::{Term, Variable};
use serde::Serialize;
use serde_json::Value;
use sparesults::{QueryResultsFormat, QueryResultsSerializer};
pub use spareval::CancellationToken;
use spareval::{InternalQuad, QueryEvaluator, QueryResults, QueryableDataset};
use spargebra::Query;
use std::cell::Cell;
use std::collections::BTreeSet;
use std::io;
use std::time::{Duration, Instant};

#[derive(Clone, Default)]
pub struct Options {
    pub cancellation: CancellationToken,
    pub timeout: Option<Duration>,
    /// Dataset items yielded to the evaluator, including named graph enumeration.
    pub max_scan_rows: Option<u64>,
    /// Successful plan tuples, counted once per node that yields them.
    pub max_plan_rows: Option<u64>,
    /// Candidate pairs tested or correlated probes started, including rejected pairs.
    pub max_join_candidates: Option<u64>,
    /// Initial and successor items visited in * and + path closures.
    pub max_path_steps: Option<u64>,
    /// ORDER BY row comparisons, not individual key comparisons.
    pub max_sort_comparisons: Option<u64>,
    /// Maximum simultaneous entries in join, ORDER BY, GROUP and DISTINCT buffers.
    /// This is a row budget. Payload widths and allocation capacities vary.
    pub max_buffered_rows: Option<u64>,
    /// SELECT solutions only. ASK has no solution sequence.
    pub max_rows: Option<u64>,
    /// Serialized answer bytes. This limit applies even when row truncation is allowed.
    pub max_output_bytes: Option<usize>,
    pub allow_truncation: bool,
    pub analyze: bool,
}

/// Optional runtime limits for one resident query or validation.
#[derive(Clone, Default)]
#[non_exhaustive]
pub struct RuntimeOptions {
    pub execution: Options,
    /// Simultaneous UTF-8 bytes in live GROUP_CONCAT accumulators, including separators.
    pub max_group_concat_bytes: Option<usize>,
    /// Total logical steps at native SHACL graph, constraint and report boundaries.
    pub max_native_shacl_work: Option<usize>,
    /// Cumulative scan, plan, join, path, sort and native validation work.
    /// A failed batch is excluded from RuntimeResponse::total_work().
    pub max_total_work: Option<usize>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RuntimeLimit {
    GroupConcatBytes,
    NativeShaclWork,
}

#[derive(Debug, Default, Serialize)]
pub struct RuntimeReport {
    pub peak_group_concat_bytes: usize,
    pub shacl_graph_work: usize,
    pub shacl_constraint_work: usize,
    pub shacl_report_work: usize,
    pub exhausted: Option<RuntimeLimit>,
}

#[derive(Debug)]
pub struct RuntimeResponse {
    pub response: Response,
    pub runtime: RuntimeReport,
}

#[doc(hidden)]
#[derive(Clone, Copy)]
pub enum NativeShaclStage {
    Graph,
    Constraint,
    Report,
}

impl RuntimeReport {
    /// Sum only non-refundable charges. Buffer occupancy and output have
    /// their own limits. Widen before adding independently metered stages.
    pub fn total_work(&self, r: &Report) -> u128 {
        [
            r.scan_rows,
            r.plan_rows,
            r.join_candidates,
            r.path_steps,
            r.sort_comparisons,
        ]
        .into_iter()
        .map(u128::from)
        .sum::<u128>()
            + self.shacl_graph_work as u128
            + self.shacl_constraint_work as u128
            + self.shacl_report_work as u128
    }
}

impl RuntimeResponse {
    pub fn total_work(&self) -> u128 {
        self.runtime.total_work(&self.response.report)
    }

    pub fn total_work_exceeded(&self) -> bool {
        self.response.report.status == Status::Failed
            && self.response.report.error.as_deref() == Some("TOTAL_WORK_EXCEEDED")
    }
}

struct RuntimeBudget<'a> {
    total_work: Cell<usize>,
    work_stopped: Cell<bool>,
    options: &'a RuntimeOptions,
    concat_bytes: Cell<usize>,
    concat_peak: Cell<usize>,
    shacl_total: Cell<usize>,
    shacl_graph: Cell<usize>,
    shacl_constraints: Cell<usize>,
    shacl_report: Cell<usize>,
    exhausted: Cell<Option<RuntimeLimit>>,
}

impl<'a> RuntimeBudget<'a> {
    fn new(options: &'a RuntimeOptions) -> Self {
        Self {
            options,
            total_work: Cell::new(0),
            work_stopped: Cell::new(false),
            concat_bytes: Cell::new(0),
            concat_peak: Cell::new(0),
            shacl_total: Cell::new(0),
            shacl_graph: Cell::new(0),
            shacl_constraints: Cell::new(0),
            shacl_report: Cell::new(0),
            exhausted: Cell::new(None),
        }
    }

    fn report(self) -> RuntimeReport {
        RuntimeReport {
            peak_group_concat_bytes: self.concat_peak.get(),
            shacl_graph_work: self.shacl_graph.get(),
            shacl_constraint_work: self.shacl_constraints.get(),
            shacl_report_work: self.shacl_report.get(),
            exhausted: self.exhausted.get(),
        }
    }
}

fn within_runtime_limit(used: usize, amount: usize, limit: Option<usize>) -> Option<usize> {
    let next = used.checked_add(amount)?;
    (next <= limit.unwrap_or(usize::MAX)).then_some(next)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Status {
    Complete,
    Truncated,
    TimedOut,
    Cancelled,
    ScanBudgetExceeded,
    PlanBudgetExceeded,
    JoinBudgetExceeded,
    PathBudgetExceeded,
    SortBudgetExceeded,
    BufferBudgetExceeded,
    ResultBudgetExceeded,
    OutputBudgetExceeded,
    Failed,
}

#[derive(Debug, Serialize)]
pub struct Report {
    pub status: Status,
    pub elapsed_ms: f64,
    pub scan_requests: u64,
    pub scan_rows: u64,
    pub plan_rows: u64,
    pub join_candidates: u64,
    pub path_steps: u64,
    pub sort_comparisons: u64,
    pub peak_buffered_rows: u64,
    pub solution_rows: u64,
    pub explanation: Option<Value>,
    pub error: Option<String>,
}

#[derive(Debug)]
pub struct Response {
    /// Standard SPARQL Results JSON, only on Complete or explicit Truncated.
    pub answer: Option<Vec<u8>>,
    pub report: Report,
}

/// Per-stage work. Peak buffer occupancy and the deadline belong to the request.
#[derive(Debug, Serialize)]
pub struct StageMetrics {
    pub elapsed_ms: f64,
    pub scan_requests: u64,
    pub scan_rows: u64,
    pub plan_rows: u64,
    pub join_candidates: u64,
    pub path_steps: u64,
    pub sort_comparisons: u64,
    pub explanation: Option<Value>,
}

/// A fresh execution scope, shared only by the iterators of this request.
pub struct Execution<'a> {
    options: &'a Options,
    runtime: Option<RuntimeBudget<'a>>,
    start: Instant,
    stop: Cell<Option<Status>>,
    requests: Cell<u64>,
    scanned: Cell<u64>,
    plan_rows: Cell<u64>,
    join_candidates: Cell<u64>,
    path_steps: Cell<u64>,
    sort_comparisons: Cell<u64>,
    buffered: Cell<u64>,
    peak_buffered: Cell<u64>,
    solutions: Cell<u64>,
    truncated: Cell<bool>,
    explanation: Cell<Option<Value>>,
}

impl<'a> Execution<'a> {
    pub fn run(options: &'a Options, work: impl FnOnce(&Self) -> Result<Vec<u8>>) -> Response {
        Self::run_request(options, None, work).response
    }

    #[doc(hidden)]
    pub fn run_with_limits(
        options: &'a RuntimeOptions,
        work: impl FnOnce(&Self) -> Result<Vec<u8>>,
    ) -> RuntimeResponse {
        Self::run_request(&options.execution, Some(options), work)
    }

    fn run_request(
        options: &'a Options,
        runtime: Option<&'a RuntimeOptions>,
        work: impl FnOnce(&Self) -> Result<Vec<u8>>,
    ) -> RuntimeResponse {
        let scope = Self {
            options,
            runtime: runtime.map(RuntimeBudget::new),
            start: Instant::now(),
            stop: Cell::new(None),
            requests: Cell::new(0),
            scanned: Cell::new(0),
            plan_rows: Cell::new(0),
            join_candidates: Cell::new(0),
            path_steps: Cell::new(0),
            sort_comparisons: Cell::new(0),
            buffered: Cell::new(0),
            peak_buffered: Cell::new(0),
            solutions: Cell::new(0),
            truncated: Cell::new(false),
            explanation: Cell::new(None),
        };
        let result = scope
            .check()
            .map_err(anyhow::Error::from)
            .and_then(|()| work(&scope));
        // EXISTS, ASK or an aggregate can consume a dataset error internally.
        // A latched stop always wins, even if the evaluator returns Ok.
        let _ = scope.check();
        // A missing return invalidates the answer even in a release build.
        if scope.buffered.get() != 0 {
            let _ = scope.halt(Status::Failed);
        }
        if let Some(budget) = &scope.runtime
            && budget.concat_bytes.get() != 0
        {
            drop(scope.halt(Status::Failed));
        }
        let (status, answer, error) = match (scope.stop.get(), result) {
            (Some(Status::Failed), _)
                if scope.runtime.as_ref().is_some_and(|b| b.work_stopped.get()) =>
            {
                (Status::Failed, None, Some("TOTAL_WORK_EXCEEDED".to_owned()))
            }
            (Some(reason), _) => (reason, None, None),
            (None, Err(e)) => (Status::Failed, None, Some(format!("{e:#}"))),
            (None, Ok(bytes)) => (
                if scope.truncated.get() {
                    Status::Truncated
                } else {
                    Status::Complete
                },
                Some(bytes),
                None,
            ),
        };
        let response = Response {
            answer,
            report: Report {
                status,
                elapsed_ms: scope.start.elapsed().as_secs_f64() * 1000.,
                scan_requests: scope.requests.get(),
                scan_rows: scope.scanned.get(),
                plan_rows: scope.plan_rows.get(),
                join_candidates: scope.join_candidates.get(),
                path_steps: scope.path_steps.get(),
                sort_comparisons: scope.sort_comparisons.get(),
                peak_buffered_rows: scope.peak_buffered.get(),
                solution_rows: scope.solutions.get(),
                explanation: scope.explanation.take(),
                error,
            },
        };
        RuntimeResponse {
            response,
            runtime: scope
                .runtime
                .map_or_else(RuntimeReport::default, RuntimeBudget::report),
        }
    }

    fn halt(&self, status: Status) -> io::Error {
        if self.stop.get().is_none() {
            self.stop.set(Some(status));
        }
        io::Error::other("query execution stopped")
    }

    #[doc(hidden)]
    pub fn check(&self) -> io::Result<()> {
        if let Some(status) = self.stop.get() {
            return Err(self.halt(status));
        }
        if self.options.cancellation.is_cancelled() {
            return Err(self.halt(Status::Cancelled));
        }
        if self
            .options
            .timeout
            .is_some_and(|limit| self.start.elapsed() >= limit)
        {
            return Err(self.halt(Status::TimedOut));
        }
        Ok(())
    }

    #[doc(hidden)]
    pub fn cancellation(&self) -> CancellationToken {
        self.options.cancellation.clone()
    }

    fn charge_work(&self, amount: usize) -> io::Result<()> {
        let Some(budget) = &self.runtime else {
            return Ok(());
        };
        let Some(limit) = budget.options.max_total_work else {
            return Ok(());
        };
        let Some(next) = within_runtime_limit(budget.total_work.get(), amount, Some(limit)) else {
            budget.work_stopped.set(true);
            return Err(self.halt(Status::Failed));
        };
        budget.total_work.set(next);
        Ok(())
    }

    fn charge(&self, used: &Cell<u64>, limit: Option<u64>, reason: Status) -> io::Result<()> {
        let n = used.get();
        if limit.is_some_and(|max| n >= max) {
            return Err(self.halt(reason));
        }
        if reason != Status::BufferBudgetExceeded {
            self.charge_work(1)?;
        }
        used.set(n.saturating_add(1));
        Ok(())
    }

    fn release(&self, n: u64) -> io::Result<()> {
        let live = self.buffered.get();
        if n > live {
            return Err(self.halt(Status::Failed));
        }
        self.buffered.set(live - n);
        Ok(())
    }

    fn reserve_concat_bytes(&self, amount: usize) -> io::Result<()> {
        let Some(budget) = &self.runtime else {
            return Ok(());
        };
        let Some(next) = within_runtime_limit(
            budget.concat_bytes.get(),
            amount,
            budget.options.max_group_concat_bytes,
        ) else {
            budget.exhausted.set(Some(RuntimeLimit::GroupConcatBytes));
            return Err(self.halt(Status::BufferBudgetExceeded));
        };
        budget.concat_bytes.set(next);
        budget.concat_peak.set(budget.concat_peak.get().max(next));
        Ok(())
    }

    fn release_concat_bytes(&self, amount: usize) -> io::Result<()> {
        let Some(budget) = &self.runtime else {
            return Ok(());
        };
        let Some(next) = budget.concat_bytes.get().checked_sub(amount) else {
            return Err(self.halt(Status::Failed));
        };
        budget.concat_bytes.set(next);
        Ok(())
    }

    #[doc(hidden)]
    pub fn charge_native_shacl(&self, stage: NativeShaclStage, amount: usize) -> io::Result<()> {
        let Some(budget) = &self.runtime else {
            return Ok(());
        };
        self.check()?;
        let Some(next) = within_runtime_limit(
            budget.shacl_total.get(),
            amount,
            budget.options.max_native_shacl_work,
        ) else {
            budget.exhausted.set(Some(RuntimeLimit::NativeShaclWork));
            return Err(self.halt(Status::Failed));
        };
        self.charge_work(amount)?;
        let current = match stage {
            NativeShaclStage::Graph => &budget.shacl_graph,
            NativeShaclStage::Constraint => &budget.shacl_constraints,
            NativeShaclStage::Report => &budget.shacl_report,
        };
        current.set(current.get() + amount);
        budget.shacl_total.set(next);
        Ok(())
    }

    fn meter<T>(
        &self,
        mut rows: impl Iterator<Item = io::Result<T>>,
    ) -> impl Iterator<Item = io::Result<T>> {
        self.requests.set(self.requests.get().saturating_add(1));
        let mut done = false;
        std::iter::from_fn(move || {
            if done {
                return None;
            }
            done = true;
            if let Err(e) = self.check() {
                return Some(Err(e));
            }
            let row = rows.next()?;
            if row.is_ok()
                && let Err(error) = self.charge(
                    &self.scanned,
                    self.options.max_scan_rows,
                    Status::ScanBudgetExceeded,
                )
            {
                return Some(Err(error));
            }
            done = false;
            Some(row)
        })
    }

    /// Input must already have passed the caller's local query admission.
    pub fn evaluate(
        &self,
        engine: &EngineV4,
        query: &Query,
        view: View,
        bindings: &[(Variable, Term)],
    ) -> Result<Vec<u8>> {
        self.evaluate_overlay(engine, query, view, bindings, &[])
    }

    /// Measure one stage without resetting the deadline, counters or first stop.
    /// Move the stage plan out so a subsequent parse failure cannot inherit it.
    pub fn measure<T>(&self, work: impl FnOnce() -> Result<T>) -> (Result<T>, StageMetrics) {
        let start = Instant::now();
        let requests = self.requests.get();
        let scanned = self.scanned.get();
        let plan = self.plan_rows.get();
        let joins = self.join_candidates.get();
        let paths = self.path_steps.get();
        let sorts = self.sort_comparisons.get();
        let result = self
            .check()
            .map_err(anyhow::Error::from)
            .and_then(|()| work());
        let result = self.check().map_err(anyhow::Error::from).and(result);
        (
            result,
            StageMetrics {
                elapsed_ms: start.elapsed().as_secs_f64() * 1000.,
                scan_requests: self.requests.get() - requests,
                scan_rows: self.scanned.get() - scanned,
                plan_rows: self.plan_rows.get() - plan,
                join_candidates: self.join_candidates.get() - joins,
                path_steps: self.path_steps.get() - paths,
                sort_comparisons: self.sort_comparisons.get() - sorts,
                explanation: self.explanation.take(),
            },
        )
    }

    /// Evaluate an admitted final SELECT/ASK with the request's default-graph additions.
    pub fn evaluate_overlay(
        &self,
        engine: &EngineV4,
        query: &Query,
        view: View,
        bindings: &[(Variable, Term)],
        added: &[[Term; 3]],
    ) -> Result<Vec<u8>> {
        self.evaluate_projected_overlay(engine, query, view, bindings, added, None)
    }

    /// Serialize the public columns of a SELECT whose evaluation also uses
    /// internal binding columns. ASK is unchanged.
    #[doc(hidden)]
    pub fn evaluate_projected_overlay(
        &self,
        engine: &EngineV4,
        query: &Query,
        view: View,
        bindings: &[(Variable, Term)],
        added: &[[Term; 3]],
        columns: Option<&[Variable]>,
    ) -> Result<Vec<u8>> {
        self.with_overlay(engine, query, view, bindings, added, |rows| {
            self.collect(rows, columns)
        })
    }

    /// Stream an admitted derived SELECT/CONSTRUCT. Final row truncation never applies here.
    pub fn visit_overlay(
        &self,
        engine: &EngineV4,
        query: &Query,
        view: View,
        bindings: &[(Variable, Term)],
        added: &[[Term; 3]],
        mut visit: impl FnMut([Term; 3]) -> Result<()>,
    ) -> Result<()> {
        self.with_overlay(engine, query, view, bindings, added, |rows| {
            EngineV4::visit_results(rows, |fact| {
                self.check()?;
                visit(fact)
            })
        })
    }

    fn with_overlay<T>(
        &self,
        engine: &EngineV4,
        query: &Query,
        view: View,
        bindings: &[(Variable, Term)],
        added: &[[Term; 3]],
        consume: impl FnOnce(QueryResults<'_>) -> Result<T>,
    ) -> Result<T> {
        self.check()?;
        ensure!(
            engine.pack.metadata().fixpoint_reached || view == View::Asserted,
            "incomplete materialization"
        );
        let overlay = super::overlay::build(&engine.pack, added);
        let graph = Metered {
            source: Dataset {
                pack: &engine.pack,
                view,
                names: delivery::names_for(
                    view,
                    &engine.named_asserted,
                    &engine.named_inferred,
                    &engine.named_closure,
                ),
                overlay: &overlay,
                scope: Some(self),
            },
            scope: self,
        };
        let mut evaluator =
            QueryEvaluator::new().with_cancellation_token(self.options.cancellation.clone());
        if self.options.analyze {
            evaluator = evaluator.compute_statistics();
        }
        let mut prepared = evaluator.prepare(query);
        for (variable, term) in bindings {
            prepared = prepared.substitute_variable(variable.clone(), term.clone());
        }
        let (results, explanation) = prepared.explain(graph);
        let output = results.map_err(anyhow::Error::from).and_then(consume);
        if self.options.analyze {
            // Read the live tree only after draining the lazy solution iterator.
            let mut bytes = Vec::new();
            // Each plan level adds an object and a children array. Leave room
            // under serde_json's default 128 levels for stage/scenario envelopes.
            explanation.write_in_json_with_max_depth(&mut bytes, 48)?;
            let mut tree: Value = serde_json::from_slice(&bytes)?;
            sanitize(&mut tree["plan"]);
            self.explanation.set(Some(tree));
        }
        output
    }

    fn collect(&self, results: QueryResults<'_>, columns: Option<&[Variable]>) -> Result<Vec<u8>> {
        self.write_output(|out| {
            let serializer = QueryResultsSerializer::from_format(QueryResultsFormat::Json);
            match results {
                QueryResults::Boolean(value) => {
                    serializer.serialize_boolean_to_writer(out, value)?;
                }
                QueryResults::Solutions(rows) => {
                    let variables = columns.unwrap_or_else(|| rows.variables());
                    let slots = columns.map(|columns| {
                        let keep: BTreeSet<_> = columns.iter().collect();
                        rows.variables()
                            .iter()
                            .map(|variable| keep.contains(variable).then(|| variable.clone()))
                            .collect::<Vec<_>>()
                    });
                    let mut writer =
                        serializer.serialize_solutions_to_writer(out, variables.to_vec())?;
                    for row in rows {
                        self.check()?;
                        let row = row?;
                        let n = self.solutions.get();
                        if self.options.max_rows.is_some_and(|cap| n >= cap) {
                            if !self.options.allow_truncation {
                                return Err(self.halt(Status::ResultBudgetExceeded).into());
                            }
                            self.truncated.set(true);
                            break;
                        }
                        if let Some(slots) = &slots {
                            writer.serialize(slots.iter().enumerate().filter_map(
                                |(index, variable)| variable.as_ref().zip(row.get(index)),
                            ))?;
                        } else {
                            writer.serialize(&row)?;
                        }
                        self.solutions.set(n.saturating_add(1));
                    }
                    writer.finish()?;
                }
                QueryResults::Graph(_) => anyhow::bail!("expected SELECT or ASK"),
            }
            Ok(())
        })
    }

    /// Encode a report with the request's output byte budget.
    #[doc(hidden)]
    pub fn encode_json(&self, report: &impl Serialize) -> Result<Vec<u8>> {
        self.write_output(|out| {
            serde_json::to_writer(out, report)?;
            Ok(())
        })
    }

    fn write_output(
        &self,
        write: impl FnOnce(&mut OutputBuffer<'_>) -> Result<()>,
    ) -> Result<Vec<u8>> {
        self.check()?;
        let mut output = OutputBuffer {
            scope: self,
            bytes: Vec::new(),
        };
        write(&mut output)?;
        self.check()?;
        Ok(output.bytes)
    }
}

const OUTPUT_WINDOW: usize = 4096;

struct OutputBuffer<'a> {
    scope: &'a Execution<'a>,
    bytes: Vec<u8>,
}

impl io::Write for OutputBuffer<'_> {
    #[inline]
    fn write(&mut self, data: &[u8]) -> io::Result<usize> {
        let offset = self.bytes.len() % OUTPUT_WINDOW;
        if offset == 0 {
            self.scope.check()?;
        }
        // Let write_all retry at the next window. An error from write
        // must never report failure after consuming part of the slice.
        let len = data.len().min(OUTPUT_WINDOW - offset);
        if let Some(limit) = self.scope.options.max_output_bytes {
            if data.len() > limit - self.bytes.len() {
                self.scope.check()?;
                return Err(self.scope.halt(Status::OutputBudgetExceeded));
            }
            // Avoid Vec's geometric growth exceeding the logical byte allowance.
            let needed = self.bytes.len() + len;
            if needed > self.bytes.capacity() {
                self.scope.check()?;
                let target = self
                    .bytes
                    .capacity()
                    .saturating_mul(2)
                    .max(OUTPUT_WINDOW)
                    .max(needed)
                    .min(limit);
                self.bytes
                    .try_reserve_exact(target - self.bytes.len())
                    .map_err(io::Error::other)?;
            }
        }
        self.bytes.extend_from_slice(&data[..len]);
        Ok(len)
    }

    fn flush(&mut self) -> io::Result<()> {
        self.scope.check()
    }
}

// The optional allocator / candidate counters have no backing meter here.
// Do not publish misleading zeroes or sampled answer bindings.
fn sanitize(node: &mut Value) {
    if let Some(object) = node.as_object_mut() {
        for key in ["sample_bindings", "candidate_rows", "allocated_bytes"] {
            object.remove(key);
        }
        if let Some(children) = object.get_mut("children").and_then(Value::as_array_mut) {
            for child in children {
                sanitize(child);
            }
        }
    }
}

pub(super) struct Metered<'a> {
    pub(super) source: Dataset<'a>,
    pub(super) scope: &'a Execution<'a>,
}
impl<'a> QueryableDataset<'a> for Metered<'a> {
    type InternalTerm = Encoded;
    type Error = io::Error;
    fn execution_probe(&self) -> Option<spareval::control::Probe<'a>> {
        use spareval::control::Work;
        let scope = self.scope;
        let limits = scope.options;
        Some(std::rc::Rc::new(move |work| {
            // A stopped request denies new work, but dropping its iterators
            // still has to return their reservations to the same scope.
            let stopped = scope.stop.get().is_some() || scope.check().is_err();
            if stopped && !matches!(work, Work::Release(_) | Work::ReleaseConcatBytes(_)) {
                return false;
            }
            let (used, cap, reason) = match work {
                Work::Poll => return true,
                Work::Retain => {
                    if scope
                        .charge(
                            &scope.buffered,
                            limits.max_buffered_rows,
                            Status::BufferBudgetExceeded,
                        )
                        .is_err()
                    {
                        return false;
                    }
                    scope
                        .peak_buffered
                        .set(scope.peak_buffered.get().max(scope.buffered.get()));
                    return true;
                }
                Work::Release(n) => {
                    return scope.release(n).is_ok() && !stopped;
                }
                Work::ReserveConcatBytes(n) => return scope.reserve_concat_bytes(n).is_ok(),
                Work::ReleaseConcatBytes(n) => {
                    return scope.release_concat_bytes(n).is_ok() && !stopped;
                }
                Work::PlanRow => (
                    &scope.plan_rows,
                    limits.max_plan_rows,
                    Status::PlanBudgetExceeded,
                ),
                Work::JoinCandidate => (
                    &scope.join_candidates,
                    limits.max_join_candidates,
                    Status::JoinBudgetExceeded,
                ),
                Work::PathStep => (
                    &scope.path_steps,
                    limits.max_path_steps,
                    Status::PathBudgetExceeded,
                ),
                Work::SortComparison => (
                    &scope.sort_comparisons,
                    limits.max_sort_comparisons,
                    Status::SortBudgetExceeded,
                ),
            };
            scope.charge(used, cap, reason).is_ok()
        }))
    }

    fn internalize_term(&self, term: Term) -> io::Result<Encoded> {
        self.scope.check()?;
        self.source.internalize_term(term)
    }
    fn externalize_term(&self, term: Encoded) -> io::Result<Term> {
        self.scope.check()?;
        self.source.externalize_term(term)
    }
    fn internal_named_graphs(&self) -> impl Iterator<Item = io::Result<Encoded>> + use<'a> {
        self.scope.meter(self.source.internal_named_graphs())
    }
    fn contains_internal_graph_name(&self, graph: &Encoded) -> io::Result<bool> {
        self.scope.check()?;
        self.source.contains_internal_graph_name(graph)
    }
    fn internal_quads_for_pattern(
        &self,
        subject: Option<&Encoded>,
        predicate: Option<&Encoded>,
        object: Option<&Encoded>,
        graph: Option<Option<&Encoded>>,
    ) -> impl Iterator<Item = io::Result<InternalQuad<Encoded>>> + use<'a> {
        self.scope.meter(
            self.source
                .internal_quads_for_pattern(subject, predicate, object, graph),
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;

    #[test]
    fn output_stops_at_the_next_byte_window_and_discards_the_prefix() {
        let opts = Options::default();
        let pending = [b'x'; OUTPUT_WINDOW * 2];
        let response = Execution::run(&opts, |scope| {
            let result = scope.write_output(|out| {
                out.write_all(b"x")?;
                opts.cancellation.cancel();
                assert_eq!(out.write(&pending)?, OUTPUT_WINDOW - 1);
                assert!(out.write_all(&pending).is_err());
                assert!(out.flush().is_err());
                Ok(())
            });
            assert!(result.is_err());
            Ok(vec![1])
        });
        assert_eq!(response.report.status, Status::Cancelled);
        assert!(response.answer.is_none());
    }

    #[test]
    fn invalid_buffer_returns_never_publish_or_replace_the_first_stop() {
        for (missing, stopped, expected) in [
            (true, false, Status::Failed),
            (false, false, Status::Failed),
            (true, true, Status::Cancelled),
            (false, true, Status::Cancelled),
        ] {
            let response = Execution::run(&Options::default(), |scope| {
                scope.buffered.set(1);
                if stopped {
                    let _ = scope.halt(Status::Cancelled);
                }
                if !missing {
                    assert!(scope.release(2).is_err());
                    assert_eq!(scope.buffered.get(), 1);
                    scope.release(1)?;
                    assert_eq!(scope.buffered.get(), 0);
                }
                Ok(vec![1])
            });
            assert_eq!(response.report.status, expected);
            assert!(response.answer.is_none());
        }
    }

    #[test]
    fn stage_deltas_saturate_and_denied_charges_do_not_count() {
        let response = Execution::run(&Options::default(), |scope| {
            scope.scanned.set(u64::MAX - 1);
            scope.plan_rows.set(3);
            let (result, stage) = scope.measure(|| {
                for _ in 0..3 {
                    scope.charge(&scope.scanned, None, Status::ScanBudgetExceeded)?;
                }
                scope.charge(&scope.plan_rows, Some(4), Status::PlanBudgetExceeded)?;
                scope.charge(&scope.plan_rows, Some(4), Status::PlanBudgetExceeded)?;
                Ok(())
            });
            assert!(result.is_err());
            assert_eq!((stage.scan_rows, stage.plan_rows), (1, 1));
            assert_eq!(stage.scan_requests, 0);
            Ok(vec![])
        });
        assert_eq!(response.report.status, Status::PlanBudgetExceeded);
        assert_eq!(response.report.scan_rows, u64::MAX);
        assert_eq!(response.report.plan_rows, 4);
        assert!(response.answer.is_none());
    }

    #[test]
    fn stopping_with_live_sort_rows_releases_the_reservations() {
        use ontokiln_pack::v4::{Metadata, PackV4};
        let engine = EngineV4::new(
            PackV4::from_statements(vec![], vec![], Metadata::new("no-rules-v1", true)).unwrap(),
        );
        let query = spargebra::SparqlParser::new()
            .parse_query("SELECT ?x WHERE { VALUES ?x { 3 2 1 } } ORDER BY ?x")
            .unwrap();
        for _ in 0..40 {
            let opts = Options {
                max_buffered_rows: Some(2),
                ..Default::default()
            };
            let response = Execution::run(&opts, |scope| {
                let result = scope.evaluate(&engine, &query, View::Closure, &[]);
                assert_eq!(scope.buffered.get(), 0);
                result
            });
            assert_eq!(response.report.peak_buffered_rows, 2);
            assert_eq!(response.report.status, Status::BufferBudgetExceeded);
            assert!(response.answer.is_none());
        }
    }

    #[test]
    fn cancellation_during_a_scan_is_sticky_even_if_a_consumer_swallows_the_error() {
        let options = Options::default();
        let cancel = options.cancellation.clone();
        let reply = Execution::run(&options, |scope| {
            let mut rows = scope.meter([Ok(1), Ok(2)].into_iter());
            assert_eq!(rows.next().unwrap()?, 1);
            std::thread::spawn(move || cancel.cancel()).join().unwrap();
            assert!(rows.next().unwrap().is_err());
            assert!(rows.next().is_none());
            Ok(vec![1])
        });
        assert_eq!(reply.report.status, Status::Cancelled);
        assert_eq!(reply.report.scan_rows, 1);
        assert!(reply.answer.is_none());
    }

    #[test]
    fn rejected_named_rows_poll_the_request_scope() {
        use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement};
        let pack = PackV4::from_statements(
            vec![
                "<urn:g>".into(),
                "<urn:o>".into(),
                "<urn:p>".into(),
                "<urn:s>".into(),
            ],
            vec![Statement {
                quad: [DEFAULT_GRAPH, 3, 2, 1],
                asserted: true,
                sources: vec![],
            }],
            Metadata::new("no-rules-v1", true),
        )
        .unwrap();
        let opts = Options::default();
        let reply = Execution::run(&opts, |scope| {
            let overlay = Default::default();
            let raw = Dataset {
                pack: &pack,
                view: View::Closure,
                names: &[0],
                overlay: &overlay,
                scope: Some(scope),
            };
            let mut rows = raw.internal_quads_for_pattern(None, None, None, None);
            // Stop after building the raw stream. The only physical row is
            // a default quad, so no named row would reach the outer meter.
            opts.cancellation.cancel();
            assert!(rows.next().unwrap().is_err());
            assert!(rows.next().is_none());
            Ok(vec![1])
        });
        assert_eq!(reply.report.status, Status::Cancelled);
        assert!(reply.answer.is_none());
    }

    #[test]
    fn cancellation_inside_a_derived_visit_is_latched_before_the_next_fact() {
        use ontokiln_pack::v4::{Metadata, PackV4};
        let engine = EngineV4::new(
            PackV4::from_statements(vec![], vec![], Metadata::new("no-rules-v1", true)).unwrap(),
        );
        let query = spargebra::SparqlParser::new()
            .parse_query("CONSTRUCT { <urn:x> <urn:p> ?o } WHERE { VALUES ?o { 1 2 3 } }")
            .unwrap();
        let opts = Options::default();
        let mut seen = 0;
        let response = Execution::run(&opts, |scope| {
            let (outcome, _) = scope.measure(|| {
                scope.visit_overlay(&engine, &query, View::Closure, &[], &[], |_| {
                    seen += 1;
                    opts.cancellation.cancel();
                    Ok(())
                })
            });
            assert!(outcome.is_err());
            // Even a consumer that suppresses the error cannot publish a result.
            Ok(vec![1])
        });
        assert_eq!(seen, 1);
        assert_eq!(response.report.status, Status::Cancelled);
        assert!(response.answer.is_none());
    }

    // VALUES only. Cancel on the first accepted unit of work, after the
    // production probe runs. No sleeps or timing assumptions.
    struct Interrupt<'a>(spareval::control::Probe<'a>);
    impl<'a> QueryableDataset<'a> for Interrupt<'a> {
        type InternalTerm = Term;
        type Error = io::Error;
        fn execution_probe(&self) -> Option<spareval::control::Probe<'a>> {
            Some(self.0.clone())
        }
        fn internal_quads_for_pattern(
            &self,
            _: Option<&Term>,
            _: Option<&Term>,
            _: Option<&Term>,
            _: Option<Option<&Term>>,
        ) -> impl Iterator<Item = io::Result<InternalQuad<Term>>> + use<'a> {
            std::iter::empty()
        }
        fn internalize_term(&self, term: Term) -> io::Result<Term> {
            Ok(term)
        }
        fn externalize_term(&self, term: Term) -> io::Result<Term> {
            Ok(term)
        }
    }

    #[test]
    fn cancellation_during_comparison_or_optional_probe_stops_the_next_candidate() {
        use ontokiln_pack::v4::{Metadata, PackV4};
        use spareval::control::Work;
        let pack =
            PackV4::from_statements(vec![], vec![], Metadata::new("no-rules-v1", true)).unwrap();
        for (text, sort) in [
            (
                "SELECT ?x WHERE { VALUES ?x { 8 6 2 7 1 4 3 5 } } ORDER BY ?x",
                true,
            ),
            (
                "SELECT ?x ?y WHERE { VALUES ?x { 1 2 } OPTIONAL {
                VALUES (?x ?y) { (1 2) (1 3) (1 4) (2 5) }
            } }",
                false,
            ),
        ] {
            let limits = Options::default();
            let token = limits.cancellation.clone();
            let query = spargebra::SparqlParser::new().parse_query(text).unwrap();
            let evaluator = QueryEvaluator::new().with_cancellation_token(token.clone());
            let reply = Execution::run(&limits, |scope| {
                let overlay = Default::default();
                let probe = Metered {
                    source: Dataset {
                        pack: &pack,
                        view: View::Closure,
                        names: &[],
                        overlay: &overlay,
                        scope: Some(scope),
                    },
                    scope,
                }
                .execution_probe()
                .unwrap();
                let dataset = Interrupt(std::rc::Rc::new(move |work| {
                    let ok = probe(work);
                    if ok
                        && matches!(
                            (sort, work),
                            (true, Work::SortComparison) | (false, Work::JoinCandidate)
                        )
                    {
                        let peer = token.clone();
                        std::thread::spawn(move || peer.cancel()).join().unwrap();
                    }
                    ok
                }));
                scope.collect(evaluator.prepare(&query).execute(dataset)?, None)
            });
            assert_eq!(
                reply.report.status,
                Status::Cancelled,
                "{text}: {:?}",
                reply.report
            );
            assert_eq!(reply.report.scan_requests, 0);
            assert_eq!(
                if sort {
                    reply.report.sort_comparisons
                } else {
                    reply.report.join_candidates
                },
                1,
                "{text}: {:?}",
                reply.report
            );
            assert!(reply.answer.is_none());
        }
    }
}
