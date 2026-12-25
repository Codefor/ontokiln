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
use sha2::{Digest, Sha256};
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
    #[arg(long, conflicts_with = "shacl")]
    core: bool,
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

fn validate_core(engine: &OntologyEngine) -> Result<()> {
    let mut shapes = Graph::default();
    for (property, value) in [
        ("targetNode", "<urn:s>"),
        ("path", "<urn:p>"),
        ("hasValue", "<urn:missing>"),
    ] {
        shapes.triples.insert([
            "<urn:shape>".into(),
            format!("<http://www.w3.org/ns/shacl#{property}>"),
            value.into(),
        ]);
    }
    let full = validate(
        engine,
        Some(&shapes),
        None,
        None,
        64,
        &Options {
            max_scan_rows: Some(0),
            ..Default::default()
        },
    );
    ensure!(
        full.report.status == Status::Complete && full.report.scan_rows == 0,
        "{full:?}"
    );
    let mut expected: Value = serde_json::from_slice(&full.answer.unwrap())?;
    ensure!(expected["report"]["violations"][0]["focus_node"] == "urn:s");
    ensure!(expected["violations"] == 1 && expected["report"]["target_count"] == 1);
    let stop = validate(
        engine,
        Some(&shapes),
        None,
        None,
        64,
        &Options {
            timeout: Some(TIMEOUT),
            ..Default::default()
        },
    );
    ensure!(
        stop.report.status == Status::TimedOut && stop.answer.is_none(),
        "{stop:?}"
    );
    ensure!(expected == engine.validate(Some(&shapes), None, None, 64)?);
    let kernel = expected["report"]["kernel"]
        .as_object_mut()
        .expect("kernel");
    kernel.remove("source_revision");
    kernel.remove("kernel_sha256");
    let digest = format!("{:x}", Sha256::digest(serde_json::to_vec(&expected)?));
    println!(
        "{}",
        json!({
            "complete_ms": full.report.elapsed_ms, "stop_ms": stop.report.elapsed_ms,
            "scan_rows": full.report.scan_rows, "report_sha256": digest,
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
    if args.core {
        return validate_core(&engine);
    }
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
