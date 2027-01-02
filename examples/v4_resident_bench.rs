//! Reproducible resident-engine benchmark. Not a production service or API.
//! The Python harness owns the independent expected answers and frozen corpus.
use anyhow::{Result, ensure};
use clap::Parser;
use ontokiln::engine::OntologyEngine;
use ontokiln::rdf_graph::Graph;
use ontokiln_compiler::v4::{Source, compile_sources};
use ontokiln_compiler::v4_materialize::{Rule, materialize};
use ontokiln_pack::v4::View;
use ontokiln_reasoner::parameters::{Parameter, ValuesTable};
use oxigraph::io::{RdfFormat, RdfParser};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

#[derive(Parser)]
#[command(about = "Measure Pack v4 build, load and resident query/SHACL independently")]
struct Args {
    #[arg(long)]
    sources: PathBuf,
    #[arg(long)]
    rules: PathBuf,
    #[arg(long)]
    queries: PathBuf,
    #[arg(long)]
    shapes: PathBuf,
    #[arg(long)]
    pack: PathBuf,
    #[arg(long)]
    output: PathBuf,
    #[arg(long, default_value = "rdfs-supported-v1")]
    profile: String,
    #[arg(long, default_value_t = 1)]
    warmups: usize,
    #[arg(long, default_value_t = 3)]
    samples: usize,
    /// Run separately from performance comparisons. Exercises budget boundaries.
    #[arg(long)]
    check_runtime: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct QueryCase {
    name: String,
    query: String,
    view: String,
    #[serde(default)]
    parameters: BTreeMap<String, Parameter>,
    #[serde(default)]
    rdf_bindings: BTreeMap<String, String>,
    #[serde(default)]
    values: Vec<ValuesTable>,
}

impl QueryCase {
    fn execute(&self, engine: &OntologyEngine, view: View) -> Result<Vec<u8>> {
        if self.parameters.is_empty() && self.rdf_bindings.is_empty() && self.values.is_empty() {
            engine.query(&self.query, view)
        } else {
            engine.query_bound(
                &self.query,
                view,
                &self.parameters,
                &self.rdf_bindings,
                &self.values,
            )
        }
    }
}

fn verify_budget(
    case: &QueryCase,
    engine: &OntologyEngine,
    view: View,
    answer: &Value,
) -> Result<Value> {
    use ontokiln::engine::controlled::{RuntimeOptions, Status, query_bound_with_runtime_limits};
    let run = |work, bytes, timeout| {
        let mut o = RuntimeOptions::default();
        o.max_total_work = work;
        o.execution.max_output_bytes = bytes;
        o.execution.timeout = timeout;
        query_bound_with_runtime_limits(
            engine,
            &case.query,
            view,
            &case.parameters,
            &case.rdf_bindings,
            &case.values,
            &o,
        )
    };
    let witness = run(None, None, None);
    ensure!(
        witness.response.report.status == Status::Complete,
        "no witness for {}",
        case.name
    );
    let n = usize::try_from(witness.total_work())?;
    let size = witness.response.answer.as_ref().unwrap().len();
    ensure!(n > 0 && size > 0);
    let exact = run(Some(n), Some(size), None);
    ensure!(
        exact.response.report.status == Status::Complete && exact.total_work() == n as u128,
        "exact work {} failed for {}: {:?}",
        n,
        case.name,
        exact.response.report
    );
    ensure!(serde_json::from_slice::<Value>(exact.response.answer.as_ref().unwrap())? == *answer);
    let short = run(Some(n - 1), None, None);
    ensure!(
        short.total_work_exceeded()
            && short.response.answer.is_none()
            && short.total_work() < n as u128,
        "work boundary for {}",
        case.name
    );
    let bytes = run(None, Some(size - 1), None);
    ensure!(
        bytes.response.report.status == Status::OutputBudgetExceeded
            && bytes.response.answer.is_none()
    );
    let late = run(None, None, Some(std::time::Duration::ZERO));
    ensure!(late.response.report.status == Status::TimedOut && late.response.answer.is_none());
    Ok(
        json!({"work":n,"output_bytes":size,"short_work_used":short.total_work(),
         "exact":"pass","one_less_work":"stopped","one_less_output":"stopped","zero_timeout":"stopped"}),
    )
}

fn view(value: &str) -> Result<View> {
    Ok(match value {
        "asserted" => View::Asserted,
        "inferred" => View::Inferred,
        "closure" => View::Closure,
        _ => anyhow::bail!("invalid benchmark view {value}"),
    })
}

fn median(values: &[f64]) -> f64 {
    let mut sorted = values.to_vec();
    sorted.sort_unstable_by(f64::total_cmp);
    let n = sorted.len();
    if n % 2 == 1 {
        sorted[n / 2]
    } else {
        (sorted[n / 2 - 1] + sorted[n / 2]) / 2.0
    }
}

fn sample<F>(warmups: usize, samples: usize, first: &Value, mut run: F) -> Result<Value>
where
    F: FnMut() -> Result<Value>,
{
    for _ in 0..warmups {
        ensure!(&run()? == first, "benchmark warmup changed the answer");
    }
    let mut times_ms = Vec::with_capacity(samples);
    for _ in 0..samples {
        let started = Instant::now();
        let result = run()?;
        let elapsed = started.elapsed().as_secs_f64() * 1_000.0;
        ensure!(&result == first, "benchmark sample changed the answer");
        times_ms.push(elapsed);
    }
    Ok(json!({"samples_ms":times_ms, "median_ms":median(&times_ms)}))
}

fn shapes_graph(path: &Path) -> Result<Graph> {
    let bytes = fs::read(path)?;
    let mut graph = Graph::default();
    for quad in RdfParser::from_format(RdfFormat::Turtle)
        .rename_blank_nodes()
        .for_reader(bytes.as_slice())
    {
        let q = quad?;
        graph.triples.insert([
            q.subject.to_string(),
            q.predicate.to_string(),
            q.object.to_string(),
        ]);
    }
    Ok(graph)
}

fn memory_stats() -> Value {
    // Only Linux offers this kernel accounting; non-Linux callers get null.
    let Ok(info) = fs::read_to_string("/proc/self/status") else {
        return Value::Null;
    };
    let field = |name: &str| -> Option<u64> {
        info.lines()
            .find_map(|line| line.strip_prefix(name))
            .and_then(|suffix| suffix.split_whitespace().next())
            .and_then(|n| n.parse::<u64>().ok())
    };
    json!({"rss_kib":field("VmRSS:"),"peak_rss_kib":field("VmHWM:")})
}

fn main() -> Result<()> {
    ensure!(
        env!("ONTOKILN_BUILD_PROFILE") == "release"
            && env!("ONTOKILN_OPT_LEVEL") != "0"
            && !cfg!(debug_assertions),
        "resident performance benchmark requires optimized Release build"
    );
    let args = Args::parse();
    ensure!(
        args.samples > 0 && args.samples <= 30 && args.warmups <= 30,
        "benchmark sample counts must be between 1 and 30"
    );
    let sources: Vec<Source> = serde_json::from_slice(&fs::read(&args.sources)?)?;
    let rules: Vec<Rule> = serde_json::from_slice(&fs::read(&args.rules)?)?;
    let cases: Vec<QueryCase> = serde_json::from_slice(&fs::read(&args.queries)?)?;
    ensure!(
        !sources.is_empty() && !cases.is_empty(),
        "empty source/query list"
    );
    let mut names = std::collections::BTreeSet::new();
    for item in &cases {
        ensure!(
            names.insert(item.name.as_str()),
            "duplicate benchmark query name"
        );
    }
    let shapes = shapes_graph(&args.shapes)?;
    let before = memory_stats();

    let now = Instant::now();
    let asserted = compile_sources(&sources)?;
    let compile_ms = now.elapsed().as_secs_f64() * 1e3;
    let now = Instant::now();
    let (materialized, stats) = materialize(asserted, &args.profile, &rules)?;
    let materialize_ms = now.elapsed().as_secs_f64() * 1e3;
    let now = Instant::now();
    let engine = OntologyEngine::from_pack(materialized)?;
    let reasoner_ms = now.elapsed().as_secs_f64() * 1e3;
    ensure!(engine.pack().metadata().fixpoint_reached, "incomplete Pack");
    let after_build = memory_stats();

    let now = Instant::now();
    engine.save_pack(&args.pack)?;
    let save_ms = now.elapsed().as_secs_f64() * 1e3;
    let pack_bytes = fs::metadata(&args.pack)?.len();
    let now = Instant::now();
    let loaded = OntologyEngine::load_pack(&args.pack)?;
    let load_ms = now.elapsed().as_secs_f64() * 1e3;
    ensure!(
        loaded.pack().quad_count() == engine.pack().quad_count(),
        "reloaded Pack quad mismatch"
    );
    let after_load = memory_stats();

    let mut measured_queries = BTreeMap::new();
    for case in cases {
        let view = view(&case.view)?;
        let original: Value = serde_json::from_slice(&case.execute(&engine, view)?)?;
        let loaded_first_start = Instant::now();
        let first: Value = serde_json::from_slice(&case.execute(&loaded, view)?)?;
        let first_ms = loaded_first_start.elapsed().as_secs_f64() * 1e3;
        ensure!(
            original == first,
            "Pack save/reload changed query {}",
            case.name
        );
        let timings = sample(args.warmups, args.samples, &first, || {
            Ok(serde_json::from_slice(&case.execute(&loaded, view)?)?)
        })?;
        let runtime = if args.check_runtime {
            Some(verify_budget(&case, &loaded, view, &first)?)
        } else {
            None
        };
        measured_queries.insert(
            case.name,
            json!({
                "view":case.view, "runtime":runtime,
                "cold_after_load_ms":first_ms,
                "median_ms":timings["median_ms"],
                "samples_ms":timings["samples_ms"],
                "result":first
            }),
        );
    }
    // The build-side engine is needed only for the query comparison. Do not
    // retain it while measuring the loaded engine's validation caches.
    drop(engine);
    let quads = loaded.pack().quad_count();
    let before_validation = memory_stats();
    // Full validator produces a rich report; record its counts + coverage
    // rather than allocating a huge second serialized JSON answer per sample.
    let summary = |result: Value| {
        json!({
            "conforms":result["conforms"],
            "checked_shapes":result["checked_shapes"],
            "violations":result["violations"],
            "coverage":result["report"]["coverage"],
            "target_count":result["report"]["target_count"],
        })
    };
    let first_started = Instant::now();
    let validation = summary(loaded.validate(Some(&shapes), None, None, 64)?);
    let cold_validation_ms = first_started.elapsed().as_secs_f64() * 1e3;
    let after_first_full = memory_stats();
    let timing = sample(args.warmups, args.samples, &validation, || {
        Ok(summary(loaded.validate(Some(&shapes), None, None, 64)?))
    })?;

    let focus = "<urn:ontokiln:kernel-bench:order/000000000>";
    let chosen = BTreeSet::from(["<urn:ontokiln:kernel-bench:ProbeShape>".to_owned()]);
    let probe = |engine: &OntologyEngine| -> Result<Value> {
        Ok(summary(engine.validate(
            Some(&shapes),
            Some(&chosen),
            Some(focus),
            64,
        )?))
    };
    // Preserve the old scenario as an explicit control. The first focused
    // request here can reuse graphs initialized by full validation.
    let now = Instant::now();
    let after_full = probe(&loaded)?;
    let after_full_ms = now.elapsed().as_secs_f64() * 1e3;
    drop(loaded);

    // A separate load gives the focus probe its own empty validation caches.
    // Loading, checking the Pack and reading RSS are outside the request timer.
    let now = Instant::now();
    let fresh = OntologyEngine::load_pack(&args.pack)?;
    let focused_load_ms = now.elapsed().as_secs_f64() * 1e3;
    ensure!(
        fresh.pack().quad_count() == quads,
        "focused Pack quad mismatch"
    );
    let before_focused = memory_stats();
    let now = Instant::now();
    let focused = probe(&fresh)?;
    let focused_cold_ms = now.elapsed().as_secs_f64() * 1e3;
    let after_first_focused = memory_stats();
    ensure!(
        focused == after_full,
        "prior full validation changed the focused result"
    );
    let focused_timing = sample(args.warmups, args.samples, &focused, || probe(&fresh))?;
    let after_validation = memory_stats();
    let report = json!({
        "schema_version":"ontokiln-v4-resident-benchmark/v2",
        "build_identity":{"mode":env!("ONTOKILN_BUILD_PROFILE"),
            "profile":env!("ONTOKILN_BUILD_PROFILE"),
            "opt_level":env!("ONTOKILN_OPT_LEVEL"),
            "rustc":env!("ONTOKILN_RUSTC_VERSION"),
            "target":env!("ONTOKILN_TARGET"), "kernel":ontokiln::identity::kernel()},
        "input":{"sources":sources,"profile":args.profile,
            "rule_count":rules.len(), "query_count":measured_queries.len()},
        "facts":{"asserted":stats.explicit_facts,
            "inferred":stats.inferred_facts,
            "quads":quads},
        "pack_bytes":pack_bytes,
        "build_ms":{"compile":compile_ms,"materialize":materialize_ms,
            "reasoner_init":reasoner_ms,"save":save_ms,"load":load_ms},
        "memory":{"before":before,"after_build":after_build,
            "after_load":after_load,"before_validation":before_validation,
            "after_first_full":after_first_full,"before_focused":before_focused,
            "after_first_focused":after_first_focused,"after_validation":after_validation},
        "samples":args.samples,"warmups":args.warmups,
        "queries":measured_queries,
        "shacl":{"cold_after_load_ms":cold_validation_ms,
            "median_ms":timing["median_ms"],
            "samples_ms":timing["samples_ms"],
            "result":validation},
        "shacl_focused":{"load_ms":focused_load_ms, "cold_after_load_ms":focused_cold_ms,
            "after_full_ms":after_full_ms,
            "median_ms":focused_timing["median_ms"],
            "samples_ms":focused_timing["samples_ms"],
            "result":focused}
    });
    if let Some(parent) = args.output.parent() {
        fs::create_dir_all(parent)?;
    }
    fs::write(&args.output, serde_json::to_vec_pretty(&report)?)?;
    println!(
        "{}",
        json!({"status":"PASS","output":args.output,
        "facts":report["facts"],"build_ms":report["build_ms"],
        "resident_query_medians_ms":measured_queries.iter()
            .map(|(key,value)|(key.clone(),value["median_ms"].clone()))
            .collect::<BTreeMap<_,_>>(),
        "resident_shacl_median_ms":report["shacl"]["median_ms"],
        "first_shacl_ms":cold_validation_ms,
        "first_shacl_focused_ms":focused_cold_ms,
        "after_full_shacl_focused_ms":after_full_ms,
        "focused_load_ms":focused_load_ms,
        "resident_shacl_focused_median_ms":report["shacl_focused"]["median_ms"],
        "peak_rss_kib":report["memory"]["after_validation"]["peak_rss_kib"]})
    );
    Ok(())
}
