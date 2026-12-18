//! Independent answers and stop conditions at the SDK boundary.
use ontokiln::engine::{
    OntologyEngine,
    controlled::{Options, Status, query, query_bound},
};
use ontokiln_compiler::v4::Source;
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fs, time::Duration};
use tempfile::tempdir;

fn engine() -> OntologyEngine {
    let tmp = tempdir().unwrap();
    let data = r#"@prefix : <urn:> .
    :a :p :b, :c .
    :b :name "B"@fr ; :p :d .
    :c :name "B"@fr .
    :a a :Dog .
    :Dog <http://www.w3.org/2000/01/rdf-schema#subClassOf> :Animal .
    :g { :a :p :b . }"#;
    let path = tmp.path().join("graph.trig");
    fs::write(&path, data).unwrap();
    let (engine, _) = OntologyEngine::build(
        &[Source {
            path,
            document_id: "graph".into(),
            format: "trig".into(),
            base_iri: None,
            expected_sha256: format!("{:x}", Sha256::digest(data)),
        }],
        "rdfs-supported-v1",
        &[],
    )
    .unwrap();
    let pack = tmp.path().join("graph.pack");
    engine.save_pack(&pack).unwrap();
    let manifest = ontokiln::artifact::describe_pack(&pack, &ontokiln::identity::kernel()).unwrap();
    OntologyEngine::load_pack_with_manifest(&pack, &json!(manifest)).unwrap()
}

const SELECT: &str = "SELECT ?s ?o WHERE { ?s <urn:p> ?o } ORDER BY ?s ?o";

#[test]
fn bound_lateral_path_preserves_optional_terms_and_bag_after_delivery() {
    let engine = engine();
    let text = "SELECT ?name WHERE { ?root <urn:p>+ ?to . LATERAL { OPTIONAL { ?to <urn:name> ?name } } } ORDER BY ?to";
    let bindings = BTreeMap::from([("root".into(), "<urn:a>".into())]);
    let reply = query_bound(
        &engine,
        text,
        View::Closure,
        &BTreeMap::new(),
        &bindings,
        &[],
        &Options {
            analyze: true,
            ..Default::default()
        },
    );
    assert_eq!(reply.report.status, Status::Complete, "{:?}", reply.report);
    let result: Value = serde_json::from_slice(&reply.answer.unwrap()).unwrap();
    let row = json!({"name":{"type":"literal","value":"B","xml:lang":"fr"}});
    assert_eq!(
        result,
        json!({"head":{"vars":["name"]},"results":{"bindings":[row,row,{}]}})
    );
    let plan = reply.report.explanation.unwrap();
    assert_eq!(plan["plan"]["number of results"], 3, "{plan}");
    assert!(!plan.to_string().contains("sample_bindings"));
    assert!(reply.report.scan_rows >= 5);
    let original = engine
        .query_bound(text, View::Closure, &BTreeMap::new(), &bindings, &[])
        .unwrap();
    assert_eq!(result, serde_json::from_slice::<Value>(&original).unwrap());
}

#[test]
fn ask_and_named_graphs_preserve_all_three_views() {
    let engine = engine();
    for (view, asserted, inferred) in [
        (View::Asserted, true, false),
        (View::Inferred, false, true),
        (View::Closure, true, true),
    ] {
        for (text, value) in [
            (
                "ASK { GRAPH <urn:g> { <urn:a> <urn:p> <urn:b> } }",
                asserted,
            ),
            ("ASK { <urn:a> a <urn:Animal> }", inferred),
        ] {
            let reply = query(
                &engine,
                text,
                view,
                &Options {
                    max_rows: Some(0),
                    analyze: true,
                    ..Default::default()
                },
            );
            assert_eq!(reply.report.status, Status::Complete);
            assert_eq!(
                serde_json::from_slice::<Value>(&reply.answer.unwrap()).unwrap()["boolean"],
                value
            );
        }
    }
}

#[test]
fn zero_exact_and_over_limit_never_confuse_complete_and_partial() {
    let engine = engine();
    for (max, allow, status, count) in [
        (0, true, Status::Truncated, 0),
        (2, false, Status::ResultBudgetExceeded, 2),
        (2, true, Status::Truncated, 2),
        (3, true, Status::Complete, 3),
        (3, false, Status::Complete, 3),
    ] {
        let reply = query(
            &engine,
            SELECT,
            View::Closure,
            &Options {
                max_rows: Some(max),
                allow_truncation: allow,
                ..Default::default()
            },
        );
        assert_eq!(reply.report.status, status);
        assert_eq!(reply.report.solution_rows, count);
        if status == Status::ResultBudgetExceeded {
            assert!(reply.answer.is_none());
            continue;
        }
        let answer: Value = serde_json::from_slice(&reply.answer.unwrap()).unwrap();
        let objects: Vec<_> = answer["results"]["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["o"]["value"].as_str().unwrap())
            .collect();
        assert_eq!(objects, &["urn:b", "urn:c", "urn:d"][..count as usize]);
    }
    let empty = query(
        &engine,
        "SELECT ?s WHERE { ?s <urn:absent> ?o }",
        View::Closure,
        &Options {
            max_rows: Some(0),
            max_scan_rows: Some(0),
            ..Default::default()
        },
    );
    assert_eq!(empty.report.status, Status::Complete);
    assert_eq!(
        serde_json::from_slice::<Value>(&empty.answer.unwrap()).unwrap()["results"]["bindings"],
        json!([])
    );
}

#[test]
fn inner_scans_cannot_publish_partial_aggregates_or_false_negatives() {
    let engine = engine();
    for text in [
        SELECT,
        "SELECT (COUNT(*) AS ?n) WHERE { ?s <urn:p> ?o }",
        "ASK { FILTER NOT EXISTS { ?s <urn:p> ?o } }",
        "SELECT ?o WHERE { <urn:a> <urn:p>+ ?o }",
        "ASK { GRAPH ?g { ?s ?p ?o } }",
    ] {
        let reply = query(
            &engine,
            text,
            View::Closure,
            &Options {
                max_scan_rows: Some(0),
                analyze: true,
                allow_truncation: true,
                ..Default::default()
            },
        );
        assert_eq!(reply.report.status, Status::ScanBudgetExceeded, "{text}");
        assert!(reply.answer.is_none());
    }
    for (limit, status) in [(2, Status::ScanBudgetExceeded), (3, Status::Complete)] {
        let reply = query(
            &engine,
            SELECT,
            View::Closure,
            &Options {
                max_scan_rows: Some(limit),
                ..Default::default()
            },
        );
        assert_eq!(reply.report.status, status);
        assert_eq!(reply.report.scan_rows, limit);
    }
}

#[test]
fn independent_requests_and_admission_fail_closed() {
    let engine = engine();
    let cancelled = Options::default();
    let token = cancelled.cancellation.clone();
    std::thread::scope(|s| {
        s.spawn(|| token.cancel()).join().unwrap();
        let peer = s.spawn(|| query(&engine, SELECT, View::Closure, &Options::default()));
        for (text, options, status) in [
            (SELECT, cancelled, Status::Cancelled),
            (
                SELECT,
                Options {
                    timeout: Some(Duration::ZERO),
                    ..Default::default()
                },
                Status::TimedOut,
            ),
            (
                "SELECT * FROM <urn:g> WHERE { ?s ?p ?o }",
                Options::default(),
                Status::Failed,
            ),
            (
                "ASK { SERVICE <urn:remote> { ?s ?p ?o } }",
                Options::default(),
                Status::Failed,
            ),
            (
                "CONSTRUCT WHERE { ?s ?p ?o }",
                Options::default(),
                Status::Failed,
            ),
        ] {
            let reply = query(&engine, text, View::Closure, &options);
            assert_eq!(reply.report.status, status);
            assert!(reply.answer.is_none());
            assert_eq!(reply.report.scan_rows, 0);
        }
        assert_eq!(peer.join().unwrap().report.solution_rows, 3);
    });
}

#[test]
fn diagnostics_do_not_turn_plain_iris_into_required_parameter_slots() {
    use ontokiln_reasoner::parameters::Parameter;
    let engine = engine();
    let text = "ASK { <urn:ontokiln:param:item> <urn:p> <urn:b> }";
    let options = Options {
        analyze: true,
        ..Default::default()
    };
    let plain = query(&engine, text, View::Asserted, &options);
    assert_eq!(plain.report.status, Status::Complete);
    assert_eq!(
        plain.answer.unwrap(),
        engine.query(text, View::Asserted).unwrap()
    );
    let missing = query_bound(
        &engine,
        text,
        View::Asserted,
        &BTreeMap::new(),
        &BTreeMap::new(),
        &[],
        &options,
    );
    assert_eq!(missing.report.status, Status::Failed);
    let parameters = BTreeMap::from([(
        "item".into(),
        Parameter::Iri {
            value: "urn:a".into(),
        },
    )]);
    let bound = query_bound(
        &engine,
        text,
        View::Asserted,
        &parameters,
        &BTreeMap::new(),
        &[],
        &options,
    );
    assert_eq!(bound.report.status, Status::Complete);
    assert_eq!(
        serde_json::from_slice::<Value>(&bound.answer.unwrap()).unwrap()["boolean"],
        true
    );
}
