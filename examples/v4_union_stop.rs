//! Measure deadline overshoot inside one Pack cursor pull.
use anyhow::{Result, ensure};
use clap::Parser;
use ontokiln::engine::{
    OntologyEngine,
    controlled::{Options, Status, query, validate},
};
use ontokiln::rdf_graph::Graph;
use ontokiln_pack::v4::{Metadata, PackV4, Statement, View};
use oxrdf::Literal;
use serde_json::{Value, json};
use std::{collections::BTreeSet, path::PathBuf, time::Duration};

const GRAPHS: u32 = 1_000_000;
const TIMEOUT: Duration = Duration::from_millis(2);
const COUNT: &str = "SELECT (COUNT(*) AS ?n) WHERE { ?s <urn:p> <urn:o> }";
const NAMED: &str = "SELECT (COUNT(*) AS ?n) WHERE { GRAPH <urn:g0999999> { ?s <urn:p> <urn:o> } }";

#[derive(Parser)]
struct Args {
    pack: PathBuf,
    #[arg(long)]
    build: bool,
    #[arg(long)]
    shacl: bool,
}

fn validate_union(engine: &OntologyEngine) -> Result<()> {
    let shape = "<urn:shape>";
    let check = "<urn:check>";
    let sh = "http://www.w3.org/ns/shacl#";
    let selection = Literal::new_simple_literal(format!(
        "SELECT $this WHERE {{ {{ {COUNT} }} FILTER(?n = 1 && $this = <urn:s>) }}"
    ));
    let shapes = Graph {
        triples: BTreeSet::from([
            [shape.into(), format!("<{sh}targetNode>"), "<urn:s>".into()],
            [shape.into(), format!("<{sh}sparql>"), check.into()],
            [check.into(), format!("<{sh}select>"), selection.to_string()],
        ]),
    };
    let run = |options: &Options| validate(engine, Some(&shapes), None, None, 64, options);
    let full = run(&Options {
        max_scan_rows: Some(1),
        ..Options::default()
    });
    ensure!(
        full.report.status == Status::Complete && full.report.scan_rows == 1,
        "{full:?}"
    );
    let answer: Value = serde_json::from_slice(&full.answer.unwrap())?;
    ensure!(answer["violations"] == 1 && answer["report"]["target_count"] == 1);
    let stop = run(&Options {
        timeout: Some(TIMEOUT),
        ..Options::default()
    });
    ensure!(
        stop.report.status == Status::TimedOut && stop.answer.is_none(),
        "{stop:?}"
    );
    println!(
        "{}",
        json!({
            "case":"shacl","complete_ms":full.report.elapsed_ms, "complete_rows":full.report.scan_rows,
            "deadline_ms":TIMEOUT.as_millis(), "stopped_ms":stop.report.elapsed_ms,
        })
    );
    Ok(())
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
    if args.shacl {
        return validate_union(&engine);
    }
    for (case, text, view, count) in [
        ("filtered", COUNT, View::Inferred, "0"),
        ("duplicates", COUNT, View::Closure, "1"),
        ("named", NAMED, View::Asserted, "1"),
    ] {
        let complete = query(
            &engine,
            text,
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
            text,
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
