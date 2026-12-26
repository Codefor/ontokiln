//! Compare a bounded rejection with complete serialization of the same SHACL report.
#[path = "support/allocations.rs"]
mod allocations;

use allocations::{LIVE, PEAK};
use anyhow::{Result, ensure};
use clap::Parser;
use ontokiln::engine::{OntologyEngine, controlled};
use ontokiln::rdf_graph::Graph;
use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement};
use ontokiln_reasoner::v4::controlled::Execution;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{path::PathBuf, sync::atomic::Ordering::Relaxed, time::Instant};

const NODES: u32 = 8_192;
const SAME_FOCUS_ROWS: u32 = 4_096;
const CAP: usize = 65_536;
const SH: &str = "http://www.w3.org/ns/shacl#";
const MESSAGE: &str =
    "A deliberately long repeated diagnostic message containing Unicode 字 and \"quotes\".";

#[derive(Parser)]
struct Args {
    pack: PathBuf,
    #[arg(long)]
    build: bool,
    #[arg(long, conflicts_with = "build")]
    prepared: bool,
    #[arg(long, conflicts_with_all = ["build", "prepared"])]
    report: bool,
    #[arg(long, requires = "report")]
    repeated: bool,
    #[arg(long, requires = "report", conflicts_with = "repeated")]
    same_focus: bool,
}

fn main() -> Result<()> {
    ensure!(
        !cfg!(debug_assertions),
        "build this benchmark in Release mode"
    );
    let args = Args::parse();
    let term = |id| format!("<urn:s{id:06}>");
    if args.build {
        let mut terms = vec!["<urn:o>".into(), "<urn:p>".into()];
        terms.extend((0..NODES).map(term));
        let rows = (0..NODES)
            .map(|id| Statement {
                quad: [DEFAULT_GRAPH, id + 2, 1, 0],
                asserted: true,
                sources: vec![],
            })
            .collect();
        return PackV4::from_statements(terms, rows, Metadata::new("no-rules-v1", true))?
            .save(&args.pack);
    }
    let engine = OntologyEngine::load_pack(&args.pack)?;
    ensure!(engine.pack().quad_count() == NODES as usize, "wrong Pack");
    let mut shapes = Graph::default();
    let shape = "<urn:shape>";
    let property = "<urn:property>";
    for (subject, local, object) in [
        (shape, "targetSubjectsOf", "<urn:p>"),
        (property, "path", "<urn:p>"),
        (property, "hasValue", "<urn:missing>"),
    ] {
        shapes
            .triples
            .insert([subject.into(), format!("<{SH}{local}>"), object.into()]);
    }
    if args.repeated {
        shapes.triples.extend([
            [shape.into(), format!("<{SH}and>"), "_:a".into()],
            [
                "_:a".into(),
                "<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>".into(),
                property.into(),
            ],
            [
                "_:a".into(),
                "<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>".into(),
                "_:b".into(),
            ],
            [
                "_:b".into(),
                "<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>".into(),
                property.into(),
            ],
            [
                "_:b".into(),
                "<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>".into(),
                "<http://www.w3.org/1999/02/22-rdf-syntax-ns#nil>".into(),
            ],
        ]);
    } else {
        shapes
            .triples
            .insert([shape.into(), format!("<{SH}property>"), property.into()]);
    }
    let message = MESSAGE.repeat(4);
    shapes.triples.insert([
        property.into(),
        format!("<{SH}message>"),
        oxrdf::Literal::new_simple_literal(&message).to_string(),
    ]);
    if args.same_focus {
        shapes.triples = [
            [shape.into(), format!("<{SH}targetNode>"), "<urn:o>".into()],
            [shape.into(), format!("<{SH}sparql>"), "_:constraint".into()],
            [
                "_:constraint".into(),
                format!("<{SH}select>"),
                oxrdf::Literal::new_simple_literal(format!(
                    "SELECT $this ?value WHERE {{ ?value <urn:p> $this }} ORDER BY ?value LIMIT {SAME_FOCUS_ROWS}",
                ))
                .to_string(),
            ],
            [
                "_:constraint".into(),
                format!("<{SH}message>"),
                oxrdf::Literal::new_simple_literal(&message).to_string(),
            ],
        ]
        .into_iter()
        .collect();
    }
    let expected_targets = if args.same_focus { 1 } else { NODES };
    let expected_violations = if args.same_focus {
        SAME_FOCUS_ROWS
    } else {
        NODES
    };
    if args.report {
        for case in ["cold", "hot"] {
            let before = LIVE.load(Relaxed);
            PEAK.store(before, Relaxed);
            let (result, stages) =
                ontokiln::shacl::measure(|| engine.validate(Some(&shapes), None, None, 64));
            let peak = PEAK.load(Relaxed) - before;
            let mut report = result?;
            ensure!(
                report["report"]["target_count"] == expected_targets
                    && report["violations"] == expected_violations
            );
            let kernel = report["report"]["kernel"].as_object_mut().expect("kernel");
            kernel.remove("source_revision");
            kernel.remove("kernel_sha256");
            let digest = format!("{:x}", Sha256::digest(serde_json::to_vec(&report)?));
            if args.same_focus {
                let rows = report["report"]["violations"]
                    .as_array()
                    .expect("violations");
                for (id, row) in rows.iter().enumerate() {
                    ensure!(
                        row["focus_node"] == "urn:o"
                            && row["value_term"] == term(id as u32)
                            && row["message"] == message
                    );
                }
            } else if args.repeated {
                let rows = report["report"]["violations"].as_array().unwrap();
                for (id, row) in rows.iter().enumerate() {
                    ensure!(
                        row["focus_node"] == format!("urn:s{id:06}")
                            && row["source_shape"] == "urn:shape"
                            && row["source_constraint_component"]
                                == format!("{SH}AndConstraintComponent")
                    );
                }
            } else {
                ensure!(
                    digest == "f995c1dd8a9125cda1615f3f107ea2245820b839bd33563b006f14a9d46c1423"
                );
            }
            println!(
                "{}",
                json!({
                    "case": case, "stages": stages, "peak_bytes_above_start": peak, "report_sha256": digest
                })
            );
        }
        return Ok(());
    }
    if args.prepared {
        return measure_prepared(&engine.validate(Some(&shapes), None, None, 64)?);
    }
    let mut full_digest = String::new();
    let mut semantic_digest = String::new();
    let mut full_bytes = 0;
    for (case, limit) in [("complete", None), ("capped", Some(CAP))] {
        let before = LIVE.load(Relaxed);
        PEAK.store(before, Relaxed);
        let reply = controlled::validate(
            &engine,
            Some(&shapes),
            None,
            None,
            64,
            &controlled::Options {
                max_output_bytes: limit,
                ..Default::default()
            },
        );
        let peak = PEAK.load(Relaxed) - before;
        if case == "complete" {
            ensure!(
                reply.report.status == controlled::Status::Complete,
                "{:?}",
                reply.report
            );
            let answer = reply.answer.as_ref().expect("complete output");
            let mut value: Value = serde_json::from_slice(answer)?;
            ensure!(value["report"]["target_count"] == NODES && value["violations"] == NODES);
            let rows = value["report"]["violations"]
                .as_array()
                .expect("violation rows");
            let expected = (0..NODES).map(|id| format!("urn:s{id:06}"));
            ensure!(
                rows.iter()
                    .zip(expected)
                    .all(|(row, name)| row["focus_node"] == name && row["message"] == message)
            );
            full_digest = format!("{:x}", Sha256::digest(answer));
            let kernel = value["report"]["kernel"].as_object_mut().expect("kernel");
            ensure!(kernel.remove("kernel_sha256").is_some());
            ensure!(kernel.remove("source_revision").is_some());
            semantic_digest = format!("{:x}", Sha256::digest(serde_json::to_vec(&value)?));
            full_bytes = answer.len();
            ensure!(full_bytes > CAP);
        } else {
            ensure!(
                reply.report.status == controlled::Status::OutputBudgetExceeded
                    && reply.answer.is_none(),
                "{:?}",
                reply.report
            );
        }
        println!(
            "{}",
            json!({
                "case":case, "report_sha256":full_digest, "semantic_sha256":semantic_digest,
                "full_bytes":full_bytes,
                "elapsed_ms":reply.report.elapsed_ms,"peak_bytes_above_start":peak,
            })
        );
    }
    Ok(())
}

// Keep the real report object resident while timing only JSON serialization.
fn measure_prepared(report: &Value) -> Result<()> {
    let expected = serde_json::to_vec(report)?;
    ensure!(expected.len() > CAP);
    for (case, limit) in [("complete", None), ("capped", Some(CAP))] {
        for serializer in ["serialize_then_check", "checked_writer"] {
            let before = LIVE.load(Relaxed);
            PEAK.store(before, Relaxed);
            let start = Instant::now();
            let answer = if serializer == "serialize_then_check" {
                let bytes = serde_json::to_vec(report)?;
                limit.is_none_or(|cap| bytes.len() <= cap).then_some(bytes)
            } else {
                let options = controlled::Options {
                    max_output_bytes: limit,
                    ..Default::default()
                };
                let reply = Execution::run(&options, |scope| scope.encode_json(report));
                ensure!(
                    reply.report.status
                        == if limit.is_some() {
                            controlled::Status::OutputBudgetExceeded
                        } else {
                            controlled::Status::Complete
                        }
                );
                reply.answer
            };
            let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
            let peak = PEAK.load(Relaxed) - before;
            ensure!(answer.as_ref() == limit.is_none().then_some(&expected));
            println!(
                "{}",
                json!({
                    "case": case, "serializer": serializer, "full_bytes": expected.len(),
                    "elapsed_ms": elapsed_ms, "peak_bytes_above_start": peak,
                })
            );
        }
    }
    Ok(())
}
