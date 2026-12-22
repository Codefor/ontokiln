use ontokiln::engine::{
    OntologyEngine,
    controlled::{self, Options, Status},
};
use ontokiln_compiler::v4::Source;
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fmt::Write, fs};

const ORIGINAL: &str = include_str!("fixtures/bound_slot/field.rq");
const LATERAL: &str = include_str!("fixtures/bound_slot/lateral.rq");

fn sample(n: usize, extra: &str) -> OntologyEngine {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("slot.ttl");
    let mut data = include_str!("fixtures/bound_slot/graph.ttl").to_owned();
    data.push_str(extra);
    for i in 0..n {
        writeln!(
            data,
            r#"ex:s{i} a ex:Slot; ex:hasEvidence ex:e{i} .
               ex:e{i} a ex:Evidence; ex:status "confirmed"; ex:revision "rev1" ."#
        )
        .unwrap();
    }
    fs::write(&path, &data).unwrap();
    OntologyEngine::build(
        &[Source {
            path,
            document_id: "sample".into(),
            format: "turtle".into(),
            base_iri: None,
            expected_sha256: format!("{:x}", Sha256::digest(data)),
        }],
        "no-rules-v1",
        &[],
    )
    .unwrap()
    .0
}

#[test]
fn field_entry_before_wide_join() {
    check(&sample(4096, ""), 128, 64);
}

#[test]
#[ignore = "requires the synthetic Pack built by v4_reader_fixture"]
fn field_entry_large_pack() {
    let path = std::env::var("ONTOKILN_READER_PACK").unwrap();
    let engine = OntologyEngine::load_pack(std::path::Path::new(&path)).unwrap();
    check(&engine, 2_000_000, 50_000);
}

fn check(engine: &OntologyEngine, budget: u64, scan_limit: u64) {
    for (path, expected) in [
        ("$.total", Some("total")),
        ("$.missing", None),
        ("", Some("wire")),
    ] {
        let mut inputs: BTreeMap<String, String> =
            serde_json::from_str(include_str!("fixtures/bound_slot/bindings.json")).unwrap();
        inputs.insert("json_path".into(), format!("\"{path}\""));
        for (name, q) in [("lateral", LATERAL), ("original", ORIGINAL)] {
            let reply = controlled::query_bound(
                engine,
                q,
                View::Asserted,
                &BTreeMap::new(),
                &inputs,
                &[],
                &Options {
                    analyze: true,
                    max_buffered_rows: Some(budget),
                    ..Default::default()
                },
            );
            eprintln!(
                "{name} {path:?} {:?} scan {} peak {} {:.3} ms",
                reply.report.status,
                reply.report.scan_rows,
                reply.report.peak_buffered_rows,
                reply.report.elapsed_ms
            );
            assert_eq!(reply.report.status, Status::Complete);
            // A hash build can be within the configured budget on a smaller
            // graph, so also reject a stream that read the unrelated evidence.
            assert!(reply.report.scan_rows < scan_limit);
            assert!(reply.report.peak_buffered_rows <= 20_000);
            let answer: Value = serde_json::from_slice(&reply.answer.unwrap()).unwrap();
            let ordinary = engine
                .query_bound(q, View::Asserted, &BTreeMap::new(), &inputs, &[])
                .unwrap();
            assert_eq!(answer, serde_json::from_slice::<Value>(&ordinary).unwrap());
            let rows = expected
                .into_iter()
                .map(|slot| {
                    json!({
                      "service":{"type":"literal","value":"demo.service"},
                      "method":{"type":"literal","value":"GetQuote"},
                      "message":{"type":"literal","value":"response"},
                      "field_path":{"type":"literal","value":"body"},
                      "json_path":{"type":"literal","value":path},
                      "entry":{"type":"uri","value":"urn:example:op"},
                      "field":{"type":"uri","value":"urn:example:body"},
                      "slot":{"type":"uri","value":format!("urn:example:{slot}")}
                    })
                })
                .collect::<Vec<_>>();
            assert_eq!(
                answer,
                json!({"head":{"vars":["service","method","message","field_path","json_path","entry","field","slot","label","type","condition"]},"results":{"bindings":rows}})
            );
        }
    }
}

#[test]
fn optional_bind_keeps_duplicate_rows_term_identity_and_negative_evidence() {
    let engine = sample(
        64,
        r#"
        ex:total ex:hasEvidence ex:second,ex:rejected;
            <http://www.w3.org/2000/01/rdf-schema#label> "Total"@en ;
            ex:sourceType "007"^^<http://www.w3.org/2001/XMLSchema#integer> .
        ex:second a ex:Evidence; ex:status "confirmed"; ex:revision "rev2" .
        ex:rejected a ex:Evidence; ex:status "confirmed","stale"; ex:revision "rev3" .
    "#,
    );
    let input = serde_json::from_str(include_str!("fixtures/bound_slot/bindings.json")).unwrap();
    for text in [ORIGINAL, LATERAL] {
        for distinct in [false, true] {
            let query = if distinct {
                text.to_owned()
            } else {
                text.replace("SELECT DISTINCT", "SELECT")
            };
            let reply = controlled::query_bound(
                &engine,
                &query,
                View::Asserted,
                &BTreeMap::new(),
                &input,
                &[],
                &Options::default(),
            );
            assert_eq!(reply.report.status, Status::Complete);
            let answer: Value = serde_json::from_slice(&reply.answer.unwrap()).unwrap();
            let rows = answer["results"]["bindings"].as_array().unwrap();
            assert_eq!(rows.len(), if distinct { 1 } else { 2 });
            for row in rows {
                assert_eq!(row, &rows[0]);
                assert_eq!(
                    row["slot"],
                    json!({"type":"uri","value":"urn:example:total"})
                );
                assert_eq!(
                    row["label"],
                    json!({"type":"literal","value":"Total","xml:lang":"en"})
                );
                assert_eq!(
                    row["type"],
                    json!({"type":"literal","value":"007","datatype":"http://www.w3.org/2001/XMLSchema#integer"})
                );
                assert!(row.get("condition").is_none());
            }
        }
    }
}
