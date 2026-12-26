//! Measure cold SHACL native construction, retry and a concurrent reader.
#[path = "support/allocations.rs"]
mod allocations;

use allocations::{LIVE, PEAK};
use anyhow::{Result, ensure};
use clap::Parser;
use ontokiln::engine::{
    OntologyEngine,
    controlled::{Options, Response, Status, validate},
};
use ontokiln::rdf_graph::Graph;
use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    path::PathBuf,
    sync::{Barrier, atomic::Ordering::Relaxed},
    thread,
    time::Duration,
};

const FACTS: u32 = 32_768;
const SH: &str = "http://www.w3.org/ns/shacl#";
const TIMEOUT: Duration = Duration::from_millis(5);

#[derive(Parser)]
struct Args {
    pack: PathBuf,
    #[arg(long)]
    build: bool,
}

fn run(engine: &OntologyEngine, shapes: &Graph, timeout: Option<Duration>) -> (Response, Value) {
    ontokiln::shacl::measure(|| {
        validate(
            engine,
            Some(shapes),
            None,
            None,
            64,
            &Options {
                timeout,
                ..Options::default()
            },
        )
    })
}

fn verify(reply: &Response) -> Result<String> {
    ensure!(reply.report.status == Status::Complete, "{reply:?}");
    let mut report: Value = serde_json::from_slice(reply.answer.as_ref().unwrap())?;
    ensure!(report["report"]["target_count"] == 1 && report["violations"] == 1);
    let violation = &report["report"]["violations"][0];
    ensure!(violation["focus_node"] == "urn:s000000");
    ensure!(violation["source_constraint_component"] == format!("{SH}ClassConstraintComponent"));
    let kernel = report["report"]["kernel"].as_object_mut().unwrap();
    kernel.remove("source_revision");
    kernel.remove("kernel_sha256");
    Ok(format!(
        "{:x}",
        Sha256::digest(serde_json::to_vec(&report)?)
    ))
}

fn main() -> Result<()> {
    ensure!(
        !cfg!(debug_assertions),
        "build this benchmark in Release mode"
    );
    let args = Args::parse();
    if args.build {
        let mut terms = vec!["<urn:o>".into(), "<urn:p>".into()];
        terms.extend((0..FACTS).map(|id| format!("<urn:s{id:06}>")));
        let rows = (0..FACTS)
            .map(|id| Statement {
                quad: [DEFAULT_GRAPH, id + 2, 1, 0],
                asserted: true,
                sources: vec![],
            })
            .collect();
        return PackV4::from_statements(terms, rows, Metadata::new("no-rules-v1", true))?
            .save(&args.pack);
    }
    let shapes = Graph {
        triples: [("targetNode", "<urn:s000000>"), ("class", "<urn:Expected>")]
            .map(|(local, value)| ["<urn:shape>".into(), format!("<{SH}{local}>"), value.into()])
            .into_iter()
            .collect(),
    };
    let engine = OntologyEngine::load_pack(&args.pack)?;
    ensure!(engine.pack().quad_count() == FACTS as usize);
    let before = LIVE.load(Relaxed);
    PEAK.store(before, Relaxed);
    let (stopped, cold) = run(&engine, &shapes, Some(TIMEOUT));
    let cold_heap = PEAK.load(Relaxed) - before;
    ensure!(
        stopped.report.status == Status::TimedOut && stopped.answer.is_none(),
        "{stopped:?}"
    );
    let (retry, warmup) = run(&engine, &shapes, None);
    let digest = verify(&retry)?;
    let (hot, warm) = run(&engine, &shapes, None);
    ensure!(verify(&hot)? == digest && warm["native_graph_builds"] == 0);
    drop(engine);

    let engine = OntologyEngine::load_pack(&args.pack)?;
    let start = Barrier::new(2);
    let (finished, reader, waiter_stats) = thread::scope(|threads| {
        let builder = threads.spawn(|| {
            start.wait();
            run(&engine, &shapes, None).0
        });
        start.wait();
        // Give the builder a head start. The phase counter and short
        // timeout distinguish waiting from starting another build.
        thread::sleep(Duration::from_millis(12));
        let (reader, stats) = run(&engine, &shapes, Some(TIMEOUT));
        (builder.join().unwrap(), reader, stats)
    });
    ensure!(verify(&finished)? == digest);
    ensure!(
        reader.report.status == Status::TimedOut && reader.answer.is_none(),
        "{reader:?}"
    );
    ensure!(waiter_stats["native_graph_builds"] == 0);
    println!(
        "{}",
        json!({
            "deadline_ms": TIMEOUT.as_millis(),
            "cold_stop_ms": stopped.report.elapsed_ms,
            "cold_builds": cold["native_graph_builds"],
            "cold_peak_bytes_above_start": cold_heap,
            "retry_ms": retry.report.elapsed_ms,
            "retry_builds": warmup["native_graph_builds"],
            "waiter_ms": reader.report.elapsed_ms,
            "owner_ms": finished.report.elapsed_ms,
            "report_sha256": digest,
        })
    );
    Ok(())
}
