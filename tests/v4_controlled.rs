//! Independent answers and stop conditions at the SDK boundary.
use ontokiln::engine::{
    OntologyEngine,
    controlled::{Options, Status, query, query_bound, save_pack},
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
fn pack_save_reports_stop_and_refuses_to_replace_previous_bytes() {
    let engine = engine();
    let dir = tempdir().unwrap();
    let original = dir.path().join("original.pack");
    let output = dir.path().join("output.pack");
    engine.save_pack(&original).unwrap();
    let bytes = fs::read(&original).unwrap();
    let cancelled = Options::default();
    cancelled.cancellation.cancel();
    let short = Options {
        max_output_bytes: Some(bytes.len() - 1),
        allow_truncation: true,
        ..Options::default()
    };
    for (options, expected) in [
        (cancelled, Status::Cancelled),
        (
            Options {
                timeout: Some(Duration::ZERO),
                ..Options::default()
            },
            Status::TimedOut,
        ),
        (short, Status::OutputBudgetExceeded),
    ] {
        let report = save_pack(&engine, &original, &options);
        assert_eq!(report.status, expected);
        assert!(!report.installed && report.error.is_none());
        assert_eq!(fs::read(&original).unwrap(), bytes);
        let report = save_pack(&engine, &output, &options);
        assert_eq!(report.status, expected);
        assert!(!report.installed && !output.exists());
        assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 1);
    }
    let exact = Options {
        max_output_bytes: Some(bytes.len()),
        ..Options::default()
    };
    let report = save_pack(&engine, &output, &exact);
    assert_eq!(report.status, Status::Complete);
    assert!(report.installed);
    assert_eq!(fs::read(&output).unwrap(), bytes);
    let refused = save_pack(&engine, &original, &exact);
    assert_eq!(refused.status, Status::Failed);
    assert!(!refused.installed && refused.error.is_some());
    assert_eq!(fs::read(&original).unwrap(), bytes);
    assert_eq!(fs::read_dir(dir.path()).unwrap().count(), 2);
}

#[test]
fn output_byte_limit_includes_query_envelope_and_closing_delimiters() {
    let engine = engine();
    for text in [
        SELECT,
        "ASK { <urn:a> <urn:p> <urn:b> }",
        "SELECT ?x WHERE { FILTER(false) }",
    ] {
        let expected = engine.query(text, View::Closure).unwrap();
        let run = |bytes| {
            query(
                &engine,
                text,
                View::Closure,
                &Options {
                    max_output_bytes: Some(bytes),
                    allow_truncation: true,
                    ..Options::default()
                },
            )
        };
        let full = run(expected.len());
        assert_eq!(full.report.status, Status::Complete, "{text}");
        assert_eq!(full.answer.unwrap(), expected);
        let short = run(expected.len() - 1);
        assert_eq!(short.report.status, Status::OutputBudgetExceeded, "{text}");
        assert!(short.answer.is_none());
    }
}

#[test]
fn bound_output_budget_counts_only_public_columns() {
    let engine = engine();
    let text = "SELECT ?s ?o WHERE {
        VALUES ?s { <urn:b> <urn:b> <urn:d> }
        OPTIONAL { ?s <urn:name> ?o }
        FILTER(isIRI(?input))
    } ORDER BY ?s";
    let binding = BTreeMap::from([("input".into(), format!("<urn:input:{}>", "x".repeat(256)))]);
    let run = |bytes| {
        query_bound(
            &engine,
            text,
            View::Closure,
            &BTreeMap::new(),
            &binding,
            &[],
            &Options {
                max_output_bytes: bytes,
                ..Options::default()
            },
        )
    };
    let unrestricted = run(None).answer.unwrap();
    let row = json!({"s":{"type":"uri","value":"urn:b"},
        "o":{"type":"literal","value":"B","xml:lang":"fr"}});
    assert_eq!(
        serde_json::from_slice::<Value>(&unrestricted).unwrap(),
        json!({"head":{"vars":["s","o"]},"results":{"bindings":[
            row, row, {"s":{"type":"uri","value":"urn:d"}}
        ]}})
    );
    let exact = run(Some(unrestricted.len()));
    assert_eq!(exact.report.status, Status::Complete);
    assert_eq!(exact.report.solution_rows, 3);
    assert_eq!(exact.answer.unwrap(), unrestricted);
    let short = run(Some(unrestricted.len() - 1));
    assert_eq!(short.report.status, Status::OutputBudgetExceeded);
    assert!(short.answer.is_none());
}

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
    assert!(plan["planning duration in seconds"].as_f64().unwrap() >= 0.);
    fn inspect(node: &Value) -> u64 {
        assert!(node["duration in seconds"].as_f64().unwrap() >= 0.);
        node["number of results"].as_u64().unwrap()
            + node["children"]
                .as_array()
                .unwrap()
                .iter()
                .map(inspect)
                .sum::<u64>()
    }
    assert_eq!(inspect(&plan["plan"]), reply.report.plan_rows);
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

const CROSS_COUNT: &str =
    "SELECT (COUNT(*) AS ?n) WHERE { VALUES ?a { 1 2 3 4 } VALUES ?b { 5 6 7 } }";

#[test]
fn join_and_plan_limits_stop_a_scan_free_count_before_publication() {
    let engine = engine();
    for analyze in [true, false] {
        for cap in [0, 5, 11, 12] {
            let options = Options {
                max_scan_rows: Some(0),
                max_join_candidates: Some(cap),
                allow_truncation: true,
                analyze,
                ..Default::default()
            };
            let reply = query(&engine, CROSS_COUNT, View::Closure, &options);
            assert_eq!(reply.report.scan_rows, 0);
            assert_eq!(reply.report.join_candidates, cap);
            assert_eq!(reply.report.explanation.is_some(), analyze);
            if cap < 12 {
                assert_eq!(reply.report.status, Status::JoinBudgetExceeded);
                assert_eq!(reply.report.solution_rows, 0);
                assert!(reply.answer.is_none());
            } else {
                assert_eq!(reply.report.status, Status::Complete);
                let v: Value = serde_json::from_slice(&reply.answer.unwrap()).unwrap();
                assert_eq!(v["results"]["bindings"][0]["n"]["value"], "12");
            }
        }
        let q = "SELECT (COUNT(*) AS ?n) WHERE { VALUES ?x { 1 2 3 } }";
        let full = query(&engine, q, View::Closure, &Options::default());
        let rows = full.report.plan_rows;
        assert!(rows > 3);
        for cap in [0, 2, rows - 1, rows] {
            let reply = query(
                &engine,
                q,
                View::Closure,
                &Options {
                    max_plan_rows: Some(cap),
                    analyze,
                    ..Default::default()
                },
            );
            assert_eq!(reply.report.plan_rows, cap);
            if cap < rows {
                assert_eq!(reply.report.status, Status::PlanBudgetExceeded);
                assert!(reply.answer.is_none());
            } else {
                assert_eq!(reply.report.status, Status::Complete);
                assert_eq!(reply.answer, full.answer);
            }
        }
    }
}

#[test]
fn interruptions_in_correlated_and_hash_joins_never_become_empty_or_optional() {
    let engine = engine();
    for text in [
        "SELECT ?a ?b WHERE { VALUES ?a { 1 2 3 } VALUES (?a ?b) { (1 8) (1 9) (3 4) } } ORDER BY ?a ?b",
        "SELECT ?a ?b WHERE { VALUES ?a { 1 2 3 } OPTIONAL { VALUES (?a ?b) { (1 8) (1 9) (3 4) } } } ORDER BY ?a ?b",
        "SELECT ?a WHERE { VALUES ?a { 1 2 3 } MINUS { VALUES ?a { 1 3 } } }",
        "ASK { FILTER NOT EXISTS { VALUES ?a { 1 2 } VALUES ?b { 3 4 } } }",
        "SELECT ?s ?o WHERE { VALUES ?s { <urn:a> <urn:b> } ?s <urn:p> ?o } ORDER BY ?s ?o",
        "SELECT ?x ?y WHERE { VALUES ?x { 1 2 } LATERAL { BIND(?x + 1 AS ?y) } } ORDER BY ?x",
        "SELECT ?s ?n WHERE { VALUES ?s { <urn:b> <urn:d> } LATERAL { OPTIONAL { ?s <urn:name> ?n } } } ORDER BY ?s",
    ] {
        let full = query(&engine, text, View::Closure, &Options::default());
        assert_eq!(full.report.status, Status::Complete, "{text}");
        assert!(full.report.join_candidates > 0, "{text}");
        assert_eq!(
            full.answer.unwrap(),
            engine.query(text, View::Closure).unwrap(),
            "{text}"
        );
        let reply = query(
            &engine,
            text,
            View::Closure,
            &Options {
                max_join_candidates: Some(0),
                allow_truncation: true,
                ..Default::default()
            },
        );
        assert_eq!(reply.report.status, Status::JoinBudgetExceeded, "{text}");
        assert!(reply.answer.is_none());
    }
}

#[test]
fn path_steps_cover_forward_reverse_closed_and_named_reachability() {
    let engine = engine();
    for text in [
        "SELECT ?o WHERE { <urn:a> <urn:p>+ ?o } ORDER BY ?o",
        "SELECT ?s WHERE { ?s <urn:p>* <urn:d> } ORDER BY ?s",
        "SELECT ?s ?o WHERE { ?s <urn:p>+ ?o } ORDER BY ?s ?o",
        "ASK { <urn:a> <urn:p>+ <urn:d> }",
        "ASK { FILTER NOT EXISTS { <urn:a> <urn:p>+ <urn:d> } }",
        "SELECT ?g WHERE { GRAPH ?g { <urn:a> <urn:p>+ <urn:b> } }",
        "SELECT ?o WHERE { GRAPH <urn:g> { <urn:a> <urn:p>* ?o } } ORDER BY ?o",
        "SELECT ?s ?o WHERE { GRAPH ?g { ?s <urn:p>* ?o } } ORDER BY ?s ?o",
    ] {
        let reply = query(
            &engine,
            text,
            View::Closure,
            &Options {
                max_path_steps: Some(0),
                analyze: true,
                ..Default::default()
            },
        );
        assert_eq!(reply.report.status, Status::PathBudgetExceeded, "{text}");
        assert_eq!(reply.report.path_steps, 0);
        assert!(reply.answer.is_none());
    }
    let text = "SELECT ?o WHERE { <urn:a> <urn:p>+ ?o } ORDER BY ?o";
    for limit in [2, 3] {
        let reply = query_bound(
            &engine,
            text,
            View::Closure,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &[],
            &Options {
                max_path_steps: Some(limit),
                ..Default::default()
            },
        );
        assert_eq!(reply.report.path_steps, limit);
        if limit == 2 {
            assert_eq!(reply.report.status, Status::PathBudgetExceeded);
            assert!(reply.answer.is_none());
        } else {
            assert_eq!(reply.report.status, Status::Complete);
            assert_eq!(
                reply.answer.unwrap(),
                engine.query(text, View::Closure).unwrap()
            );
        }
    }
}

#[test]
fn interruptible_order_preserves_odd_runs_duplicates_and_multikey_order() {
    let engine = engine();
    for len in [0, 1, 2, 3, 7, 16, 31, 64, 129, 513, 1025] {
        let mut pairs: Vec<_> = (0..len).map(|i| ((i * 19) % 13, (i * 7) % 9)).collect();
        let mut text = "SELECT ?a ?b WHERE { VALUES (?a ?b) {".to_owned();
        for (a, b) in &pairs {
            text.push_str(&format!("({a} {b}) "));
        }
        text.push_str("} } ORDER BY DESC(?a) ASC(?b)");
        let reply = query(&engine, &text, View::Closure, &Options::default());
        assert_eq!(reply.report.status, Status::Complete);
        let n = reply.report.sort_comparisons;
        assert_eq!(n == 0, len < 2);
        assert_eq!(reply.report.scan_rows, 0);
        let answer = reply.answer.unwrap();
        let json: Value = serde_json::from_slice(&answer).unwrap();
        let got: Vec<(i32, i32)> = json["results"]["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| {
                let val = |key: &str| row[key]["value"].as_str().unwrap().parse().unwrap();
                (val("a"), val("b"))
            })
            .collect();
        pairs.sort_by_key(|&(a, b)| (std::cmp::Reverse(a), b));
        assert_eq!(got, pairs);
        assert_eq!(answer, engine.query(&text, View::Closure).unwrap());
        let exact = query(
            &engine,
            &text,
            View::Closure,
            &Options {
                max_sort_comparisons: Some(n),
                ..Default::default()
            },
        );
        assert_eq!(exact.answer.unwrap(), answer);
        if n > 0 {
            let short = query(
                &engine,
                &text,
                View::Closure,
                &Options {
                    max_sort_comparisons: Some(n - 1),
                    max_rows: Some(1),
                    allow_truncation: true,
                    ..Default::default()
                },
            );
            assert_eq!(short.report.status, Status::SortBudgetExceeded);
            assert_eq!(short.report.sort_comparisons, n - 1);
            assert_eq!(short.report.solution_rows, 0);
            assert!(short.answer.is_none());
        }
    }
}

#[test]
fn monotone_order_uses_one_comparison_per_adjacent_pair() {
    let engine = engine();
    for (values, expected) in [
        ("5 4 3 2 1", vec!["1", "2", "3", "4", "5"]),
        ("1 2 2 3 4", vec!["1", "2", "2", "3", "4"]),
    ] {
        let text = format!("SELECT ?x WHERE {{ VALUES ?x {{ {values} }} }} ORDER BY ?x");
        let reply = query(
            &engine,
            &text,
            View::Closure,
            &Options {
                max_sort_comparisons: Some(4),
                ..Options::default()
            },
        );
        assert_eq!(reply.report.status, Status::Complete);
        assert_eq!(reply.report.sort_comparisons, 4);
        let answer: Value = serde_json::from_slice(&reply.answer.unwrap()).unwrap();
        let got: Vec<_> = answer["results"]["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["x"]["value"].as_str().unwrap())
            .collect();
        assert_eq!(got, expected);
    }
}

#[test]
fn buffered_rows_are_live_across_nested_operators_and_released_on_early_drop() {
    let engine = engine();
    for (text, peak) in [
        // Three retained rows, then an unbounded stream of probes. The
        // aggregate adds a single group, independent of input cardinality.
        (CROSS_COUNT, 4),
        (
            "SELECT ?a ?b WHERE { VALUES ?a { 1 2 3 4 } VALUES ?b { 5 6 7 } } ORDER BY ?b ?a",
            15,
        ),
        ("SELECT ?x WHERE { VALUES ?x { 3 1 2 } } ORDER BY ?x", 3),
        ("SELECT DISTINCT ?x WHERE { VALUES ?x { 3 1 2 1 3 } }", 3),
        (
            "SELECT ?x (COUNT(*) AS ?n) WHERE { VALUES ?x { 3 1 2 1 3 } } GROUP BY ?x",
            3,
        ),
        (
            "SELECT (COUNT(DISTINCT ?x) AS ?n) WHERE { VALUES ?x { 3 1 2 1 3 } }",
            4,
        ),
        (
            "SELECT (COUNT(DISTINCT *) AS ?n) WHERE { VALUES ?x { 3 1 2 1 3 } }",
            4,
        ),
        (
            "SELECT (SUM(DISTINCT ?x) AS ?n) WHERE { VALUES ?x { 3 1 2 1 3 } }",
            4,
        ),
        // Both joins retain the build, with no materialized hash matches.
        (
            "SELECT ?a ?b WHERE { VALUES ?a { 1 2 3 } OPTIONAL {
            VALUES (?a ?b) { (1 8) (1 9) (3 4) } } }",
            3,
        ),
        (
            "SELECT ?a ?b WHERE {
            { SELECT ?a WHERE { VALUES ?a { 1 1 3 5 } } LIMIT 100 }
            { SELECT ?a ?b WHERE { VALUES (?a ?b) { (1 8) (1 9) (3 4) } } LIMIT 100 }
        }",
            3,
        ),
        (
            "SELECT ?a WHERE { VALUES ?a { 1 2 3 } MINUS { VALUES ?a { 1 3 } } }",
            2,
        ),
        (
            "SELECT ?a WHERE { VALUES ?a { 1 2 3 } MINUS { VALUES ?a { 1 2 UNDEF } } }",
            3,
        ),
        (
            "ASK { FILTER NOT EXISTS { VALUES ?a { 1 2 } VALUES ?b { 3 4 } } }",
            2,
        ),
        // LIMIT abandons two sorted rows on every iteration. All reservations
        // must be returned before the next LATERAL invocation.
        (
            "SELECT ?x ?y WHERE { VALUES ?x { 1 2 3 4 5 } LATERAL {
            SELECT ?y WHERE { VALUES ?y { 8 2 5 } } ORDER BY ?y LIMIT 1 } }",
            3,
        ),
        (
            "SELECT ?x ?n WHERE { VALUES ?x { 1 2 3 4 } LATERAL {
            SELECT (COUNT(DISTINCT ?z) AS ?n) WHERE { VALUES ?z { 2 3 2 4 } } } } ORDER BY ?x",
            7,
        ),
    ] {
        let execute = |limit, analyze| {
            query(
                &engine,
                text,
                View::Closure,
                &Options {
                    max_buffered_rows: Some(limit),
                    allow_truncation: true,
                    analyze,
                    ..Default::default()
                },
            )
        };
        for (cut, analyze) in [(0, false), (peak - 1, true)] {
            let reply = execute(cut, analyze);
            assert_eq!(
                reply.report.status,
                Status::BufferBudgetExceeded,
                "{text}: {:?}",
                reply.report
            );
            assert_eq!(reply.report.peak_buffered_rows, cut);
            assert!(reply.answer.is_none());
        }
        let exact = execute(peak, true);
        assert_eq!(exact.report.status, Status::Complete, "{text}");
        assert_eq!(exact.report.peak_buffered_rows, peak, "{text}");
        // GROUP BY without ORDER BY may enumerate hash keys in either order.
        let mut expected: Value =
            serde_json::from_slice(&engine.query(text, View::Closure).unwrap()).unwrap();
        let mut actual: Value = serde_json::from_slice(&exact.answer.unwrap()).unwrap();
        if !text.contains("ORDER BY") {
            for answer in [&mut expected, &mut actual] {
                if let Some(rows) = answer
                    .pointer_mut("/results/bindings")
                    .and_then(Value::as_array_mut)
                {
                    rows.sort_by_key(Value::to_string);
                }
            }
        }
        assert_eq!(actual, expected, "{text}");
    }
}

// Pin the prior stack pop order without using the other evaluation mode as
// the oracle. A resumed left join must never synthesize an extra probe row.
#[test]
fn streaming_hash_bucket_keeps_multiplicity_order_and_optional_fallback() {
    let engine = engine();
    let inner = "SELECT ?k ?a ?v WHERE {
        { SELECT ?k ?a WHERE { VALUES (?k ?a) { (1 11) (2 21) (3 31) (1 11) (4 41) } } LIMIT 500 }
        { SELECT ?k ?v WHERE { VALUES (?k ?v) { (1 7) (1 8) (1 8) (2 5) } } LIMIT 500 }
    }";
    let optional = inner.replace("{ SELECT ?k ?v", "OPTIONAL { SELECT ?k ?v");
    let filtered = optional
        .replace("OPTIONAL { SELECT", "OPTIONAL { { SELECT")
        .replace(
            "(2 5) } } LIMIT 500 }",
            "(2 5) } } LIMIT 500 } FILTER(?v + ?a >= 19) }",
        );
    let conflict = "SELECT ?k ?a ?v WHERE {
        { SELECT ?k ?a WHERE { VALUES (?k ?a) { (1 11) (1 12) (2 13) (3 14) (3 14) } } LIMIT 500 }
        OPTIONAL { SELECT ?k ?a ?v WHERE {
            VALUES (?k ?a ?v) { (1 11 7) (1 12 8) (1 UNDEF 9) (2 99 5) }
        } LIMIT 500 }
    }";
    let check = |text: &str, expected: &[(u32, u32, Option<u32>)], peak| {
        let integer = |n: u32| json!({"type":"literal","datatype":"http://www.w3.org/2001/XMLSchema#integer","value":n.to_string()});
        let rows: Vec<_> = expected
            .iter()
            .map(|&(k, a, v)| {
                let mut row = json!({"k":integer(k),"a":integer(a)});
                if let Some(v) = v {
                    row["v"] = integer(v);
                }
                row
            })
            .collect();
        let wanted = json!({"head":{"vars":["k","a","v"]},"results":{"bindings":rows}});
        let plain = engine.query(text, View::Closure).unwrap();
        assert_eq!(
            serde_json::from_slice::<Value>(&plain).unwrap(),
            wanted,
            "{text}"
        );
        let execute = |limit| {
            query(
                &engine,
                text,
                View::Closure,
                &Options {
                    max_join_candidates: Some(limit),
                    max_buffered_rows: Some(peak),
                    allow_truncation: true,
                    ..Default::default()
                },
            )
        };
        let full = execute(7);
        assert_eq!(full.report.status, Status::Complete, "{text}");
        assert_eq!(full.report.join_candidates, 7);
        assert_eq!(full.report.peak_buffered_rows, peak);
        assert_eq!(full.answer.as_deref(), Some(plain.as_slice()));
        let stop = execute(6);
        assert_eq!(stop.report.status, Status::JoinBudgetExceeded);
        assert_eq!(stop.report.join_candidates, 6);
        assert!(stop.answer.is_none());
    };
    let a = (1, 11, Some(8));
    let b = (1, 11, Some(7));
    let c = (2, 21, Some(5));
    let d = (3, 31, None);
    let e = (4, 41, None);
    check(inner, &[a, a, b, c, a, a, b], 4);
    check(&optional, &[a, a, b, c, d, a, a, b, e], 4);
    check(&filtered, &[a, a, c, d, a, a, e], 6);
    check(
        conflict,
        &[
            (1, 11, Some(9)),
            b,
            (1, 12, Some(9)),
            (1, 12, Some(8)),
            (2, 13, None),
            (3, 14, None),
            (3, 14, None),
        ],
        4,
    );
}

#[test]
fn hash_limit_pulls_only_the_required_candidates_and_releases_the_build() {
    let engine = engine();
    // Keep the probe side larger so the planner builds the 1025-row bucket.
    let probes = "(1 11)".repeat(1026);
    let entries = (0..1025).map(|n| format!("(1 {n})")).collect::<String>();
    for op in ["", "OPTIONAL"] {
        let text = format!(
            "SELECT ?a ?v WHERE {{
            {{ SELECT ?k ?a WHERE {{ VALUES (?k ?a) {{ {probes} }} }} LIMIT 4096 }}
            {op} {{ SELECT ?k ?v WHERE {{ VALUES (?k ?v) {{ {entries} }} }} LIMIT 1025 }}
        }} LIMIT 1"
        );
        let execute = |cap, buffer| {
            query(
                &engine,
                &text,
                View::Closure,
                &Options {
                    max_join_candidates: Some(cap),
                    max_buffered_rows: Some(buffer),
                    analyze: true,
                    ..Default::default()
                },
            )
        };
        let stopped = execute(0, 1025);
        assert_eq!(stopped.report.status, Status::JoinBudgetExceeded);
        assert!(stopped.answer.is_none());
        let short = execute(1, 1024);
        assert_eq!(short.report.status, Status::BufferBudgetExceeded);
        assert!(short.answer.is_none());
        let exact = execute(1, 1025);
        assert_eq!(exact.report.status, Status::Complete);
        assert_eq!(exact.report.join_candidates, 1);
        assert_eq!(exact.report.peak_buffered_rows, 1025);
        let answer = exact.answer.unwrap();
        assert_eq!(answer, engine.query(&text, View::Closure).unwrap());
        let result: Value = serde_json::from_slice(&answer).unwrap();
        let rows = result["results"]["bindings"].as_array().unwrap();
        assert_eq!(rows.len(), 1);
        assert_eq!(rows[0]["a"]["value"], "11");
        assert_eq!(rows[0]["v"]["value"], "1024");
    }
}

#[test]
fn zero_buffer_allows_streaming_and_slice_pulls_one_product_candidate() {
    let engine = engine();
    let streaming = query(
        &engine,
        "SELECT ?x WHERE { VALUES ?x { 3 1 2 } }",
        View::Closure,
        &Options {
            max_buffered_rows: Some(0),
            ..Default::default()
        },
    );
    assert_eq!(streaming.report.status, Status::Complete);
    assert_eq!(streaming.report.peak_buffered_rows, 0);
    assert_eq!(streaming.report.solution_rows, 3);

    let text = "SELECT ?a ?b WHERE { VALUES ?a { 1 2 3 4 } VALUES ?b { 5 6 7 } } LIMIT 1";
    let first = query(
        &engine,
        text,
        View::Closure,
        &Options {
            max_buffered_rows: Some(3),
            max_join_candidates: Some(1),
            ..Default::default()
        },
    );
    assert_eq!(first.report.status, Status::Complete);
    assert_eq!(first.report.join_candidates, 1);
    assert_eq!(first.report.solution_rows, 1);
    assert_eq!(first.report.peak_buffered_rows, 3);
    assert_eq!(
        first.answer.unwrap(),
        engine.query(text, View::Closure).unwrap()
    );
}

#[path = "v4_controlled/derived.rs"]
mod derived;

#[test]
fn aborted_order_by_keeps_the_scan_reason_and_reader_reusable() {
    let engine = engine();
    let text = "SELECT ?o WHERE { <urn:a> <urn:p> ?o } ORDER BY ?o";
    for analyze in [false, true] {
        let mut options = Options {
            analyze,
            max_scan_rows: Some(1),
            ..Default::default()
        };
        let stopped = query(&engine, text, View::Asserted, &options);
        assert_eq!(stopped.report.status, Status::ScanBudgetExceeded);
        assert_eq!(stopped.report.scan_rows, 1);
        assert_eq!(stopped.report.peak_buffered_rows, 1);
        assert!(stopped.answer.is_none());
        options.max_scan_rows = None;
        let next = query(&engine, text, View::Asserted, &options);
        assert_eq!(next.report.status, Status::Complete);
        let answer: Value = serde_json::from_slice(&next.answer.unwrap()).unwrap();
        assert_eq!(
            answer["results"]["bindings"],
            json!([
                {"o":{"type":"uri","value":"urn:b"}},
                {"o":{"type":"uri","value":"urn:c"}}
            ])
        );
    }
}

#[test]
fn cartesian_pages_preserve_candidate_order_at_the_build_and_probe_boundaries() {
    let engine = engine();
    for count in [511, 512, 513, 1025] {
        let values = (0..count)
            .map(|x| x.to_string())
            .collect::<Vec<_>>()
            .join(" ");
        // Equal sides force a multi-page build in either orientation. Read
        // through one entire fan-out, then resume on the next probe.
        let limit = count + 2;
        let text = format!(
            "SELECT ?a ?b WHERE {{ VALUES ?a {{ {values} }} VALUES ?b {{ {values} }} }} LIMIT {limit}"
        );
        let run = |rows, candidates| {
            query(
                &engine,
                &text,
                View::Asserted,
                &Options {
                    max_buffered_rows: Some(rows),
                    max_join_candidates: Some(candidates),
                    ..Default::default()
                },
            )
        };
        let cut = run(count - 1, limit);
        assert_eq!(cut.report.status, Status::BufferBudgetExceeded);
        assert_eq!(cut.report.peak_buffered_rows, count - 1);
        assert!(cut.answer.is_none());
        let cut = run(count, limit - 1);
        assert_eq!(cut.report.status, Status::JoinBudgetExceeded);
        assert_eq!(cut.report.join_candidates, limit - 1);
        assert!(cut.answer.is_none());
        let exact = run(count, limit);
        assert_eq!(exact.report.status, Status::Complete);
        assert_eq!(exact.report.peak_buffered_rows, count);
        assert_eq!(exact.report.join_candidates, limit);
        assert_eq!(exact.report.solution_rows, limit);
        assert_eq!(
            exact.answer.unwrap(),
            engine.query(&text, View::Asserted).unwrap()
        );
    }
}

#[test]
fn reverse_order_swaps_across_pages_without_extra_comparisons() {
    let engine = engine();
    let values = (0..1025)
        .rev()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(" ");
    let text = format!("SELECT ?x WHERE {{ VALUES ?x {{ {values} }} }} ORDER BY ?x");
    let reply = query(
        &engine,
        &text,
        View::Asserted,
        &Options {
            max_sort_comparisons: Some(1024),
            max_buffered_rows: Some(1025),
            ..Default::default()
        },
    );
    assert_eq!(reply.report.status, Status::Complete);
    assert_eq!(reply.report.sort_comparisons, 1024);
    let answer: Value = serde_json::from_slice(&reply.answer.unwrap()).unwrap();
    let rows = answer["results"]["bindings"].as_array().unwrap();
    assert_eq!(rows.len(), 1025);
    for (i, row) in rows.iter().enumerate() {
        assert_eq!(row["x"]["value"], i.to_string());
    }
}

#[test]
fn group_concat_byte_limit_counts_live_utf8_and_separators() {
    use ontokiln::engine::controlled::{
        RuntimeLimit, RuntimeOptions, query_bound_with_runtime_limits, query_with_runtime_limits,
    };

    let engine = engine();
    let text = r#"
        SELECT ?group (STRLEN(GROUP_CONCAT(?value; SEPARATOR="·")) AS ?length)
        WHERE {
          VALUES (?group ?value) {
            (<urn:one> "é") (<urn:two> "x")
            (<urn:one> "字") (<urn:two> "yz")
          }
        } GROUP BY ?group ORDER BY ?group
    "#;
    let run = |limit| {
        let mut options = RuntimeOptions::default();
        options.max_group_concat_bytes = Some(limit);
        options.execution.max_buffered_rows = Some(10);
        options.execution.max_output_bytes = Some(1024);
        options.execution.allow_truncation = true;
        query_with_runtime_limits(&engine, text, View::Closure, &options)
    };
    let refused = run(11);
    assert_eq!(refused.response.report.status, Status::BufferBudgetExceeded);
    assert_eq!(
        refused.runtime.exhausted,
        Some(RuntimeLimit::GroupConcatBytes)
    );
    assert!(refused.response.answer.is_none());
    assert!(refused.runtime.peak_group_concat_bytes <= 11);

    let exact = run(12);
    assert_eq!(exact.runtime.peak_group_concat_bytes, 12);
    assert_eq!(exact.response.report.status, Status::Complete, "{exact:?}");
    assert_eq!(exact.runtime.exhausted, None);
    let bytes = exact.response.answer.unwrap();
    assert_eq!(bytes, engine.query(text, View::Closure).unwrap());
    let answer: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(answer["results"]["bindings"][0]["length"]["value"], "3");
    assert_eq!(answer["results"]["bindings"][1]["length"]["value"], "4");

    let mut options = RuntimeOptions::default();
    options.max_group_concat_bytes = Some(12);
    let early_drop = query_with_runtime_limits(
        &engine,
        &text.replace("ORDER BY ?group", "LIMIT 1"),
        View::Closure,
        &options,
    );
    assert_eq!(
        early_drop.response.report.status,
        Status::Complete,
        "{early_drop:?}"
    );
    assert_eq!(early_drop.response.report.solution_rows, 1);
    assert_eq!(early_drop.runtime.peak_group_concat_bytes, 12);

    let bound = text.replace(
        "VALUES (?group ?value)",
        "FILTER(?selector = <urn:check>) VALUES (?group ?value)",
    );
    let run_bound = |limit| {
        let mut options = RuntimeOptions::default();
        options.max_group_concat_bytes = Some(limit);
        query_bound_with_runtime_limits(
            &engine,
            &bound,
            View::Closure,
            &BTreeMap::new(),
            &BTreeMap::from([("selector".into(), "<urn:check>".into())]),
            &[],
            &options,
        )
    };
    let refused = run_bound(11);
    assert_eq!(refused.response.report.status, Status::BufferBudgetExceeded);
    assert!(refused.response.answer.is_none());
    let exact = run_bound(12);
    assert_eq!(exact.response.report.status, Status::Complete, "{exact:?}");
    assert_eq!(exact.response.answer, Some(bytes));

    let mut options = RuntimeOptions::default();
    options.max_group_concat_bytes = Some(7);
    let distinct = query_with_runtime_limits(
        &engine,
        r#"SELECT (STRLEN(GROUP_CONCAT(DISTINCT ?v; SEPARATOR="·")) AS ?length)
           WHERE { VALUES ?v { "é" "é" "字" } }"#,
        View::Closure,
        &options,
    );
    assert_eq!(
        distinct.response.report.status,
        Status::Complete,
        "{distinct:?}"
    );
    assert_eq!(distinct.runtime.peak_group_concat_bytes, 7);
}

#[test]
fn total_work_covers_bound_paths_lateral_and_retry_after_cancel() {
    use ontokiln::engine::controlled::{
        RuntimeOptions, query_bound_with_runtime_limits, query_with_runtime_limits,
    };
    let engine = engine();
    let request = |cap| {
        let mut options = RuntimeOptions::default();
        options.max_total_work = cap;
        query_bound_with_runtime_limits(
            &engine,
            "SELECT ?to ?name WHERE { ?root <urn:p>+ ?to . LATERAL { OPTIONAL { ?to <urn:name> ?name } } } ORDER BY ?to",
            View::Closure,
            &BTreeMap::new(),
            &BTreeMap::from([("root".into(), "<urn:a>".into())]),
            &[],
            &options,
        )
    };
    let ok = request(None);
    let n = usize::try_from(ok.total_work()).unwrap();
    assert!(n > 0 && ok.response.report.path_steps > 0 && ok.response.report.join_candidates > 0);
    let exact = request(Some(n));
    assert_eq!(exact.response.report.status, Status::Complete);
    assert_eq!(exact.response.answer, ok.response.answer);
    let answer: Value = serde_json::from_slice(exact.response.answer.as_ref().unwrap()).unwrap();
    let rows = answer["results"]["bindings"].as_array().unwrap();
    assert_eq!(
        rows.iter()
            .map(|r| r["to"]["value"].as_str().unwrap())
            .collect::<Vec<_>>(),
        ["urn:b", "urn:c", "urn:d"]
    );
    let denied = request(Some(n - 1));
    assert!(denied.total_work_exceeded() && denied.response.answer.is_none());
    assert_eq!(denied.total_work(), (n - 1) as u128);
    let query = "ASK { <urn:a> <urn:p> <urn:b> }";
    let run =
        |opts: &RuntimeOptions| query_with_runtime_limits(&engine, query, View::Closure, opts);
    let mut opts = RuntimeOptions::default();
    let baseline = run(&opts);
    opts.max_total_work = Some(baseline.total_work().try_into().unwrap());
    assert_eq!(baseline.response.report.status, Status::Complete);
    for _ in 0..1000 {
        let mut cancelled = RuntimeOptions::default();
        cancelled.max_total_work = opts.max_total_work;
        cancelled.execution.cancellation.cancel();
        let stopped = run(&cancelled);
        assert_eq!(stopped.response.report.status, Status::Cancelled);
        assert_eq!(stopped.total_work(), 0);
        assert!(stopped.response.answer.is_none());
        let fresh = run(&opts);
        assert_eq!(fresh.response.answer, baseline.response.answer);
        assert_eq!(fresh.total_work(), baseline.total_work());
    }
}
