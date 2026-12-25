//! Measure deadline overshoot inside one default-union pull.
use anyhow::{Result, ensure};
use clap::Parser;
use ontokiln::engine::{
    OntologyEngine,
    controlled::{Options, Status, query},
};
use ontokiln_pack::v4::{Metadata, PackV4, Statement, View};
use serde_json::{Value, json};
use std::{path::PathBuf, time::Duration};

const GRAPHS: u32 = 1_000_000;
const TIMEOUT: Duration = Duration::from_millis(2);
const COUNT: &str = "SELECT (COUNT(*) AS ?n) WHERE { ?s <urn:p> <urn:o> }";

#[derive(Parser)]
struct Args {
    pack: PathBuf,
    #[arg(long)]
    build: bool,
}

fn main() -> Result<()> {
    ensure!(
        !cfg!(debug_assertions),
        "build the benchmark in Release mode"
    );
    let args = Args::parse();
    if args.build {
        let mut terms: Vec<_> = (0..GRAPHS).map(|id| format!("<urn:g{id:07}>")).collect();
        terms.extend(["<urn:o>", "<urn:p>", "<urn:s>"].map(str::to_owned));
        let rows = (0..GRAPHS)
            .map(|graph| Statement {
                quad: [graph, GRAPHS + 2, GRAPHS + 1, GRAPHS],
                asserted: true,
                sources: vec![],
            })
            .collect();
        return PackV4::from_statements(terms, rows, Metadata::new("no-rules-v1", true))?
            .save(&args.pack);
    }

    let engine = OntologyEngine::load_pack(&args.pack)?;
    ensure!(engine.pack().quad_count() == GRAPHS as usize, "wrong Pack");
    for (case, view, count) in [
        ("filtered", View::Inferred, "0"),
        ("duplicates", View::Closure, "1"),
    ] {
        let complete = query(
            &engine,
            COUNT,
            view,
            &Options {
                max_scan_rows: Some(count.parse()?),
                ..Options::default()
            },
        );
        ensure!(complete.report.status == Status::Complete, "{complete:?}");
        let answer: Value = serde_json::from_slice(&complete.answer.unwrap())?;
        ensure!(answer["results"]["bindings"][0]["n"]["value"] == count);

        let stopped = query(
            &engine,
            COUNT,
            view,
            &Options {
                timeout: Some(TIMEOUT),
                ..Options::default()
            },
        );
        ensure!(
            stopped.report.status == Status::TimedOut && stopped.answer.is_none(),
            "fixture must exceed the deadline: {stopped:?}"
        );
        println!(
            "{}",
            json!({
                "case": case, "physical_rows": GRAPHS, "complete_rows": complete.report.scan_rows,
                "complete_ms": complete.report.elapsed_ms,
                "deadline_ms": TIMEOUT.as_millis(), "stopped_ms": stopped.report.elapsed_ms,
            })
        );
    }
    Ok(())
}
