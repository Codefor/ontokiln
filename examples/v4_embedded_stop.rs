//! Measure cold and warm validation with Shapes embedded in a resident Pack.
#[path = "support/allocations.rs"]
mod allocations;

use allocations::{LIVE, PEAK};
use anyhow::{Result, ensure};
use clap::Parser;
use ontokiln::engine::{
    OntologyEngine,
    controlled::{Options, Response, Status, validate},
};
use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    path::{Path, PathBuf},
    sync::{Barrier, atomic::Ordering::Relaxed},
    thread,
    time::{Duration, Instant},
};

const FACTS: u32 = 262_144;
const SH: &str = "http://www.w3.org/ns/shacl#";
const STEM: &str = "<urn:embedded:s000000>";
const PREDICATE: &str = "<urn:embedded:p>";
const OBJECT: &str = "<urn:embedded:o>";
const SHAPE: &str = "<urn:embedded:shape>";
const PROPERTY: &str = "<urn:embedded:property>";
const GRAPH: &str = "<urn:embedded:named>";
const WINDOW: Duration = Duration::from_millis(5);

#[derive(Parser)]
struct Args {
    pack: PathBuf,
    #[arg(long)]
    build: bool,
    #[arg(long, conflicts_with = "build")]
    cancel: bool,
    #[arg(long, conflicts_with_all = ["build", "cancel"])]
    complete: bool,
}

fn build(path: &Path) -> Result<()> {
    let shapes = [
        [SHAPE.into(), format!("<{SH}targetNode>"), STEM.into()],
        [SHAPE.into(), format!("<{SH}property>"), PROPERTY.into()],
        [PROPERTY.into(), format!("<{SH}path>"), PREDICATE.into()],
        [
            PROPERTY.into(),
            format!("<{SH}minCount>"),
            "\"2\"^^<http://www.w3.org/2001/XMLSchema#integer>".into(),
        ],
    ];
    let subjects: Vec<_> = (0..FACTS)
        .map(|i| format!("<urn:embedded:s{i:06}>"))
        .collect();
    let mut terms = subjects.clone();
    terms.extend([GRAPH.into(), OBJECT.into(), PREDICATE.into()]);
    terms.extend(shapes.iter().flatten().cloned());
    terms.sort_unstable();
    terms.dedup();
    let index = |word: &str| {
        terms
            .binary_search_by(|term| term.as_str().cmp(word))
            .unwrap() as u32
    };
    let id_p = index(PREDICATE);
    let id_o = index(OBJECT);
    let mut rows: Vec<_> = subjects
        .iter()
        .map(|subject| Statement {
            quad: [DEFAULT_GRAPH, index(subject), id_p, id_o],
            asserted: true,
            sources: vec![],
        })
        .collect();
    rows.push(Statement {
        quad: [index(GRAPH), index(STEM), id_p, id_o],
        asserted: false,
        sources: vec![],
    });
    rows.extend(shapes.iter().map(|[s, p, o]| Statement {
        quad: [DEFAULT_GRAPH, index(s), index(p), index(o)],
        asserted: true,
        sources: vec![],
    }));
    PackV4::from_statements(terms, rows, Metadata::new("no-rules-v1", true))?.save(path)
}

fn run(engine: &OntologyEngine, options: &Options) -> Response {
    validate(engine, None, None, None, 64, options)
}

fn verify(reply: &Response) -> Result<String> {
    ensure!(reply.report.status == Status::Complete, "{reply:?}");
    let mut value: Value = serde_json::from_slice(reply.answer.as_ref().unwrap())?;
    ensure!(value["conforms"] == false && value["violations"] == 1);
    ensure!(value["report"]["target_count"] == 1);
    let row = &value["report"]["violations"][0];
    ensure!(row["focus_node"] == "urn:embedded:s000000");
    ensure!(row["source_constraint_component"] == format!("{SH}MinCountConstraintComponent"));
    let kernel = value["report"]["kernel"].as_object_mut().unwrap();
    kernel.remove("source_revision");
    kernel.remove("kernel_sha256");
    Ok(format!("{:x}", Sha256::digest(serde_json::to_vec(&value)?)))
}

fn main() -> Result<()> {
    let args = Args::parse();
    if args.build {
        return build(&args.pack);
    }
    ensure!(!cfg!(debug_assertions), "use Release for timing");
    let engine = OntologyEngine::load_pack(&args.pack)?;
    ensure!(engine.pack().quad_count() == FACTS as usize + 5);
    let before = LIVE.load(Relaxed);
    PEAK.store(before, Relaxed);
    if args.complete {
        let (first, stages) = ontokiln::shacl::measure(|| run(&engine, &Options::default()));
        let peak = PEAK.load(Relaxed).saturating_sub(before);
        let digest = verify(&first)?;
        let hot = run(&engine, &Options::default());
        ensure!(verify(&hot)? == digest);
        println!(
            "{}",
            json!({
                "kernel": ontokiln::identity::kernel(),
                "cold_complete_ms": first.report.elapsed_ms,
                "cold_peak_bytes_above_start": peak,
                "hot_ms": hot.report.elapsed_ms,
                "stages": stages,
                "report_sha256":digest,
            })
        );
        return Ok(());
    }
    let (stopped, after_signal_ms) = if args.cancel {
        let options = Options::default();
        let barrier = Barrier::new(2);
        thread::scope(|threads| {
            let signal = threads.spawn(|| {
                barrier.wait();
                thread::sleep(WINDOW);
                let moment = Instant::now();
                options.cancellation.cancel();
                moment
            });
            barrier.wait();
            let stopped = run(&engine, &options);
            let end = Instant::now();
            let sent = signal.join().unwrap();
            (
                stopped,
                Some(end.saturating_duration_since(sent).as_secs_f64() * 1000.),
            )
        })
    } else {
        (
            run(
                &engine,
                &Options {
                    timeout: Some(WINDOW),
                    ..Options::default()
                },
            ),
            None,
        )
    };
    let expect = if args.cancel {
        Status::Cancelled
    } else {
        Status::TimedOut
    };
    ensure!(
        stopped.report.status == expect && stopped.answer.is_none(),
        "{stopped:?}"
    );
    let stopped_heap = PEAK.load(Relaxed).saturating_sub(before);
    let retained_heap = LIVE.load(Relaxed).saturating_sub(before);
    let retry = run(&engine, &Options::default());
    let digest = verify(&retry)?;
    let hot = run(&engine, &Options::default());
    ensure!(verify(&hot)? == digest);
    println!(
        "{}",
        json!({
            "kernel": ontokiln::identity::kernel(),
            "stop": stopped.report.status,
            "cold_stop_ms":stopped.report.elapsed_ms,
            "signal_to_return_ms":after_signal_ms,
            "cold_peak_bytes_above_start":stopped_heap,
            "retained_bytes_above_start":retained_heap,
            "retry_ms":retry.report.elapsed_ms, "hot_ms":hot.report.elapsed_ms,
            "report_sha256":digest,
        })
    );
    Ok(())
}
