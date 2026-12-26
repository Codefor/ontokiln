//! Frozen single-focus SHACL-SPARQL benchmark over a shared resident Pack.
#[path = "support/allocations.rs"]
mod allocations;

use allocations::{LIVE, PEAK};
use anyhow::{Result, ensure};
use clap::Parser;
use ontokiln::{engine::OntologyEngine, rdf_graph::Graph};
use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement};
use oxrdf::Literal;
use serde_json::{Value, json};
use std::{collections::BTreeSet, path::PathBuf, sync::atomic::Ordering::Relaxed, time::Instant};

const FACTS: u32 = 100_000;
const SH: &str = "http://www.w3.org/ns/shacl#";
const FOCUS: &str = "<urn:s000000>";
const SHAPE: &str = "<urn:shape>";
const CONSTRAINT: &str = "_:check";

#[derive(Parser)]
struct Args {
    pack: PathBuf,
    #[arg(long)]
    build: bool,
}

fn fixture() -> Result<OntologyEngine> {
    let mut terms = vec!["<urn:g>".into(), "<urn:o>".into(), "<urn:p>".into()];
    terms.extend((0..FACTS).map(|id| format!("<urn:s{id:06}>")));
    let statements = (0..FACTS)
        .map(|id| Statement {
            quad: [0, id + 3, 2, 1],
            asserted: true,
            sources: vec![],
        })
        .chain([Statement {
            quad: [DEFAULT_GRAPH, 3, 2, 1],
            asserted: true,
            sources: vec![],
        }])
        .collect();
    OntologyEngine::from_pack(PackV4::from_statements(
        terms,
        statements,
        Metadata::new("no-rules-v1", true),
    )?)
}

fn validate(engine: &OntologyEngine, shapes: &Graph, selected: &BTreeSet<String>) -> Result<Value> {
    let before = LIVE.load(Relaxed);
    PEAK.store(before, Relaxed);
    let started = Instant::now();
    let report = engine.validate(Some(shapes), Some(selected), Some(FOCUS), 64)?;
    let elapsed_ms = started.elapsed().as_secs_f64() * 1000.0;
    let peak_bytes = PEAK.load(Relaxed) - before;
    let violations = &report["report"]["violations"];
    ensure!(
        report["checked_shapes"] == 1
            && report["report"]["target_count"] == 1
            && report["conforms"] == false
            && report["violations"] == 1
            && violations[0]["focus_node"] == "urn:s000000"
            && violations[0]["source_shape"] == "urn:shape",
        "unexpected report: {report}"
    );
    drop(report);
    Ok(json!({
        "elapsed_ms": elapsed_ms,
        "peak_bytes_above_start": peak_bytes,
        "retained_bytes_above_start": LIVE.load(Relaxed) as i64 - before as i64,
    }))
}

fn main() -> Result<()> {
    ensure!(
        !cfg!(debug_assertions),
        "build the benchmark in Release mode"
    );
    let args = Args::parse();
    if args.build {
        return fixture()?.save_pack(&args.pack);
    }
    let engine = OntologyEngine::load_pack(&args.pack)?;
    ensure!(
        engine.pack().quad_count() == FACTS as usize + 1,
        "wrong Pack"
    );
    let shapes = Graph {
        triples: BTreeSet::from([
            [
                SHAPE.into(),
                "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>".into(),
                format!("<{SH}NodeShape>"),
            ],
            [SHAPE.into(), format!("<{SH}sparql>"), CONSTRAINT.into()],
            [
                CONSTRAINT.into(),
                format!("<{SH}select>"),
                Literal::new_simple_literal(
                    "SELECT $this WHERE {
                     { SELECT (COUNT(*) AS ?n) WHERE { <urn:s000000> <urn:p> <urn:o> } }
                     FILTER NOT EXISTS { GRAPH ?g { $this <urn:p> <urn:o> } }
                     FILTER(?n = 1 && $this = <urn:s000000>) }",
                )
                .to_string(),
            ],
        ]),
    };
    let selected = BTreeSet::from([SHAPE.to_owned()]);
    let first = validate(&engine, &shapes, &selected)?;
    let hot = (0..3)
        .map(|_| validate(&engine, &shapes, &selected))
        .collect::<Result<Vec<_>>>()?;
    println!("{}", json!({"first": first, "hot": hot}));
    Ok(())
}
