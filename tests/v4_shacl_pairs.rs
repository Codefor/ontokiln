//! Independent SHACL Core §4.5 property-pair answers.
use ontokiln::engine::OntologyEngine;
use ontokiln_compiler::v4::Source;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs;
use tempfile::tempdir;

fn run(rdf: &str, check: impl Fn(&OntologyEngine)) {
    let dir = tempdir().unwrap();
    let path = dir.path().join("pairs.trig");
    let rdf = format!("@prefix sh: <http://www.w3.org/ns/shacl#> .\n{rdf}");
    fs::write(&path, &rdf).unwrap();
    let data = Source {
        path,
        document_id: "pairs".into(),
        format: "trig".into(),
        expected_sha256: format!("{:x}", Sha256::digest(rdf)),
        base_iri: None,
    };
    let (engine, _) = OntologyEngine::build(&[data], "no-rules-v1", &[]).unwrap();
    check(&engine);
    let path = dir.path().join("data.pack");
    engine.save_pack(&path).unwrap();
    check(&OntologyEngine::load_pack(&path).unwrap());
}

#[test]
fn incomparable_values_keep_every_failing_pair() {
    // W3C property/lessThan-002. Both values fail against both strings.
    run(
        r#"
        <urn:x> <urn:first> 1, 2 ; <urn:second> "a", "b" .
        <urn:S> a sh:NodeShape ; sh:targetNode <urn:x> ; sh:property <urn:P> .
        <urn:P> sh:path <urn:first> ; sh:lessThan <urn:second> .
    "#,
        |engine| {
            let report = engine.validate(None, None, None, 64).unwrap();
            assert_eq!(report["conforms"], false);
            assert_eq!(report["violations"], 4);
            let rows = report["report"]["violations"].as_array().unwrap();
            assert_eq!(rows.len(), 4);
            for (left, right) in [("1", "a"), ("1", "b"), ("2", "a"), ("2", "b")] {
                let expected = json!({
                    "focus_node": "urn:x", "focus_term": "<urn:x>", "path": "<urn:first>",
                    "source_shape": "urn:P", "shape_ref": "urn:P",
                    "source_constraint_component": "http://www.w3.org/ns/shacl#LessThanConstraintComponent",
                    "message": "SHACL nested constraint violation",
                    "value": left, "value_term": format!(r#""{left}"^^<http://www.w3.org/2001/XMLSchema#integer>"#),
                    "compared_property": "<urn:second>", "compared_term": format!(r#""{right}""#),
                });
                assert!(rows.contains(&expected), "{report}");
            }
        },
    );
}

fn violations(engine: &OntologyEngine) -> Vec<Value> {
    let report = engine.validate(None, None, None, 64).unwrap();
    report["report"]["violations"].as_array().unwrap().clone()
}

#[test]
fn ordered_pairs_use_typed_values_and_the_union() {
    run(
        r#"
        <urn:x> <urn:p> 2 ; <urn:q> 10 ; <urn:r> 2.0 .
        <urn:g> { <urn:x> <urn:q> 10, 2.0 . }
        <urn:S> sh:targetNode <urn:x> ; sh:path <urn:p> ;
            sh:lessThan <urn:q>, <urn:r>, <urn:empty> ; sh:lessThanOrEquals <urn:q> .
    "#,
        |engine| {
            let rows = violations(engine);
            assert_eq!(rows.len(), 2, "{rows:?}");
            for property in ["<urn:q>", "<urn:r>"] {
                assert!(rows.iter().any(|r| r["compared_property"] == property
                    && r["compared_term"]
                        == r#""2.0"^^<http://www.w3.org/2001/XMLSchema#decimal>"#
                    && r["source_constraint_component"]
                        == "http://www.w3.org/ns/shacl#LessThanConstraintComponent"));
            }
        },
    );
}

#[test]
fn property_sets_compare_term_identity_in_both_directions() {
    run(
        r#"
        <urn:x> <urn:p> 1, <urn:t> ; <urn:q> "1", <urn:t> .
        <urn:S> sh:targetNode <urn:x> ; sh:path <urn:p> ;
            sh:equals <urn:q> ; sh:disjoint <urn:q> .
    "#,
        |engine| {
            let rows = violations(engine);
            assert_eq!(rows.len(), 3, "{rows:?}");
            for (component, term) in [
                (
                    "Equals",
                    r#""1"^^<http://www.w3.org/2001/XMLSchema#integer>"#,
                ),
                ("Equals", r#""1""#),
                ("Disjoint", "<urn:t>"),
            ] {
                let iri = format!("http://www.w3.org/ns/shacl#{component}ConstraintComponent");
                assert!(rows.iter().any(|r| r["value_term"] == term && r["source_constraint_component"] == iri));
            }
        },
    );
}

#[test]
fn pair_limit_aborts_the_report_even_when_all_comparisons_pass() {
    let ints = |start: usize, len: usize| {
        (start..start + len)
            .map(|n| n.to_string())
            .collect::<Vec<_>>()
            .join(", ")
    };
    let rdf = format!(
        r#"
        <urn:x> <urn:p> {} ; <urn:q> {} .
        <urn:S> sh:targetNode <urn:x> ; sh:path <urn:p> ; sh:lessThan <urn:q> .
    "#,
        ints(0, 64),
        ints(100, 65)
    );
    run(&rdf, |engine| {
        let err = engine.validate(None, None, None, 64).unwrap_err();
        assert_eq!(err.to_string(), "SHACL property pair budget exceeded");
        let retry = engine
            .validate(None, None, Some("<urn:other>"), 64)
            .unwrap();
        assert_eq!(retry["conforms"], true);
    });
}

#[test]
fn bad_predicate_aborts_validation_but_incomparable_terms_are_results() {
    run(
        r#"
        <urn:x> <urn:p> <urn:id> ; <urn:q> <urn:id>, "text" .
        <urn:S> sh:targetNode <urn:x> ; sh:path <urn:p> ; sh:lessThanOrEquals <urn:q> .
        <urn:T> sh:targetNode <urn:x> ; sh:path <urn:p> ; sh:lessThan "bad" .
    "#,
        |engine| {
            let selected = std::collections::BTreeSet::from(["<urn:S>".into()]);
            let report = engine.validate(None, Some(&selected), None, 64).unwrap();
            assert_eq!(report["violations"], 2);
            let err = engine.validate(None, None, None, 64).unwrap_err();
            assert_eq!(err.to_string(), "sh:lessThan requires an IRI");
            assert_eq!(
                engine.validate(None, Some(&selected), None, 64).unwrap(),
                report
            );
        },
    );
}
