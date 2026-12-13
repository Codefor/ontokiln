//! Public Rust adapters against independent answers, on both sides of persistence.
use ontokiln::engine::{DerivedOptions, OntologyEngine};
use ontokiln_compiler::{v4::Source, v4_materialize::Rule};
use ontokiln_pack::v4::View;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, path::Path};
use tempfile::tempdir;

fn input(dir: &Path) -> Source {
    let path = dir.join("data.ttl");
    let rdf = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:invoice> <urn:paid> <urn:bank> .
        <urn:needsReceipt> a sh:NodeShape ;
            sh:targetSubjectsOf <urn:closed> ;
            sh:property <urn:receiptShape> .
        <urn:receiptShape> sh:path <urn:receipt> ; sh:minCount 1 .
    "#;
    fs::write(&path, rdf).unwrap();
    Source {
        path,
        document_id: "data.ttl".into(),
        format: "turtle".into(),
        expected_sha256: format!("{:x}", Sha256::digest(rdf)),
        base_iri: None,
    }
}

fn rule(from: &str, to: &str) -> Rule {
    let atom = |p: &str| vec!["?s".into(), format!("<urn:{p}>"), "?o".into()];
    Rule {
        rule_id: to.into(),
        head: atom(to),
        body: vec![atom(from)],
        filters: vec![],
    }
}

fn boolean(reply: Vec<u8>) -> bool {
    serde_json::from_slice::<Value>(&reply).unwrap()["boolean"]
        .as_bool()
        .unwrap()
}

fn check_reads(engine: &OntologyEngine) -> Value {
    let closed = "ASK { <urn:invoice> <urn:closed> <urn:bank> }";
    let receipt = "ASK { <urn:invoice> <urn:receipt> <urn:bank> }";
    for (view, expected) in [
        (View::Asserted, false),
        (View::Inferred, true),
        (View::Closure, true),
    ] {
        assert_eq!(boolean(engine.query(closed, view).unwrap()), expected);
    }
    let assets = [
        "CONSTRUCT { ?s <urn:pending> ?o } WHERE { ?s <urn:closed> ?o }".into(),
        "CONSTRUCT { ?s <urn:receipt> ?o } WHERE { ?s <urn:pending> ?o }".into(),
    ];
    let run = |view, facts, rows| {
        engine.query_with_derived(
            receipt,
            view,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &[],
            DerivedOptions {
                queries: &assets,
                max_derived_facts: facts,
                max_intermediate_rows: rows,
            },
        )
    };
    assert!(!boolean(run(View::Asserted, 0, 0).unwrap()));
    for (facts, rows) in [(1, 2), (2, 1)] {
        let error = run(View::Closure, facts, rows).unwrap_err();
        assert!(error.to_string().contains("BUDGET_EXHAUSTED"), "{error}");
    }
    assert!(boolean(run(View::Closure, 2, 2).unwrap()));
    assert!(!boolean(engine.query(receipt, View::Closure).unwrap()));
    assert!(
        engine
            .query("ASK FROM <urn:remote> { ?s ?p ?o }", View::Closure)
            .is_err()
    );

    // The inferred target must be visited, with no receipt from the overlay.
    let report = engine.validate(None, None, None, 64).unwrap();
    assert_eq!(report["report"]["target_count"], 1);
    assert_eq!(report["violations"], 1);
    assert_eq!(report["conforms"], false);
    assert!(engine.validate(None, None, None, 0).is_err());
    assert_eq!(engine.validate(None, None, None, 64).unwrap(), report);
    report
}

#[test]
fn custom_chain_views_overlay_and_validation_survive_delivery() {
    let dir = tempdir().unwrap();
    // Put the consumer first, so one pass cannot produce the expected answer.
    let rules = [rule("settled", "closed"), rule("paid", "settled")];
    let (original, stats) =
        OntologyEngine::build(&[input(dir.path())], "datalog-v1", &rules).unwrap();
    assert_eq!(stats.inferred_facts, 2);
    let expected = check_reads(&original);
    let path = dir.path().join("data.pack");
    original.save_pack(&path).unwrap();
    let bytes = fs::read(&path).unwrap();
    assert!(original.save_pack(&path).is_err());
    assert_eq!(fs::read(&path).unwrap(), bytes);
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    assert_eq!(check_reads(&loaded), expected);
    assert_eq!(check_reads(&original), expected);
    let copy = dir.path().join("copy.pack");
    loaded.save_pack(&copy).unwrap();
    assert_eq!(fs::read(copy).unwrap(), bytes);
}

#[test]
fn incomplete_inputs_do_not_publish_an_engine() {
    let dir = tempdir().unwrap();
    let source = input(dir.path());
    fs::write(&source.path, "<urn:s> <urn:p> <urn:o> .").unwrap();
    assert!(OntologyEngine::build(&[source], "datalog-v1", &[]).is_err());
    let (engine, _) = OntologyEngine::build(&[input(dir.path())], "no-rules-v1", &[]).unwrap();
    let path = dir.path().join("data.pack");
    engine.save_pack(&path).unwrap();
    let bytes = fs::read(&path).unwrap();
    fs::write(&path, &bytes[..bytes.len() - 1]).unwrap();
    assert!(OntologyEngine::load_pack(&path).is_err());
    assert!(boolean(
        engine
            .query(
                "ASK { <urn:invoice> <urn:paid> <urn:bank> }",
                View::Asserted
            )
            .unwrap()
    ));
}
