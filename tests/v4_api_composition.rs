//! Public Rust adapters against independent answers, on both sides of persistence.
use ontokiln::engine::{DerivedOptions, OntologyEngine};
use ontokiln_compiler::{v4::Source, v4_materialize::Rule};
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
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
            sh:property <urn:receiptShape>, <urn:closedShape> .
        <urn:closedShape> sh:path <urn:closed> ; sh:minCount 1 .
        <urn:empty> a sh:NodeShape .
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
    for (who, expected) in [("<urn:invoice>", true), ("<urn:other>", false)] {
        let bindings = BTreeMap::from([("who".to_string(), who.to_string())]);
        let reply = engine
            .query_bound(
                "ASK { ?who <urn:closed> <urn:bank> }",
                View::Inferred,
                &BTreeMap::new(),
                &bindings,
                &[],
            )
            .unwrap();
        assert_eq!(boolean(reply), expected);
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
    assert_eq!(report["checked_shapes"], 2);
    assert_eq!(report["report"]["target_count"], 1);
    assert_eq!(report["violations"], 1);
    assert_eq!(report["conforms"], false);
    // Changing focus to another node loses both properties. The default
    // target above has one inferred property but no persistent receipt.
    let focused = engine
        .validate(None, None, Some("<urn:other>"), 64)
        .unwrap();
    assert_eq!(focused["violations"], 2);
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
fn derived_columns_are_named_and_each_visit_counts_across_reload() {
    let dir = tempdir().unwrap();
    let (original, _) = OntologyEngine::build(&[input(dir.path())], "no-rules-v1", &[]).unwrap();
    let path = dir.path().join("projection.pack");
    original.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    let assets = [
        "SELECT ?o ?s ?p WHERE { VALUES (?p ?o ?s) {
            (<urn:stage> <urn:fresh> <urn:invoice>)
            (<urn:stage> <urn:fresh> <urn:invoice>)
        } }"
        .into(),
        "CONSTRUCT { ?v <urn:destination> ?bank }
         WHERE { ?s <urn:stage> ?v . ?s <urn:paid> ?bank }"
            .into(),
    ];
    let query = "SELECT ?v WHERE {
        <urn:invoice> <urn:stage> ?v . ?v <urn:destination> <urn:bank>
    }";
    for engine in [&original, &loaded] {
        let run = |count, rows, facts| {
            engine.query_with_derived(
                query,
                View::Asserted,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &[],
                DerivedOptions {
                    queries: &assets[..count],
                    max_derived_facts: facts,
                    max_intermediate_rows: rows,
                },
            )
        };
        let expected = serde_json::json!([{"v":{"type":"uri","value":"urn:fresh"}}]);
        let result: Value = serde_json::from_slice(&run(2, 3, 2).unwrap()).unwrap();
        assert_eq!(result["results"]["bindings"], expected);
        // Two SELECT visits yield one unique fact. CONSTRUCT adds one of each.
        for failed in [run(1, 1, 1), run(2, 2, 2), run(2, 3, 1)] {
            assert!(failed.unwrap_err().to_string().contains("BUDGET_EXHAUSTED"));
        }
        let none: Value =
            serde_json::from_slice(&engine.query(query, View::Asserted).unwrap()).unwrap();
        assert_eq!(none["results"]["bindings"], serde_json::json!([]));
    }
}

#[test]
fn derived_limits_span_assets_and_stop_at_the_first_error() {
    let dir = tempdir().unwrap();
    let (original, _) = OntologyEngine::build(&[input(dir.path())], "no-rules-v1", &[]).unwrap();
    let path = dir.path().join("limits.pack");
    original.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    let select = |value: &str| {
        format!(
            "SELECT ?s ?p ?o WHERE {{ VALUES (?s ?p ?o) {{ (<urn:s> <urn:p> <urn:{value}>) }} }}"
        )
    };
    let query = "ASK { <urn:s> <urn:p> <urn:a> }";
    for engine in [&original, &loaded] {
        let run = |assets: &[String], rows, facts| {
            engine.query_with_derived(
                query,
                View::Closure,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &[],
                DerivedOptions {
                    queries: assets,
                    max_derived_facts: facts,
                    max_intermediate_rows: rows,
                },
            )
        };
        assert!(!boolean(run(&[], 0, 0).unwrap()));
        let repeated = vec![select("a"); 33];
        assert!(boolean(run(&repeated[..32], 32, 1).unwrap()));
        assert!(
            run(&repeated, 33, 1)
                .unwrap_err()
                .to_string()
                .contains("at most 32")
        );
        let prefix = [select("a"), select("a"), select("b")];
        assert!(boolean(run(&prefix, 3, 2).unwrap()));
        // An invalid later asset must never mask the first rejected row.
        let chain = [select("a"), select("a"), select("b"), "not a query".into()];
        for (rows, facts, reason) in [
            (0, 0, "intermediate row"),
            (1, 1, "intermediate row"),
            (2, 1, "intermediate row"),
            (3, 1, "fact"),
            (3, 0, "fact"),
        ] {
            let err = run(&chain, rows, facts).unwrap_err();
            assert_eq!(
                err.to_string(),
                format!("BUDGET_EXHAUSTED|derived query {reason} limit")
            );
        }
        assert!(!boolean(engine.query(query, View::Closure).unwrap()));
    }
}

#[test]
fn derived_chain_reads_all_prior_facts_and_discards_failures() {
    let dir = tempdir().unwrap();
    let (original, _) = OntologyEngine::build(&[input(dir.path())], "no-rules-v1", &[]).unwrap();
    let file = dir.path().join("dependent.pack");
    original.save_pack(&file).unwrap();
    let loaded = OntologyEngine::load_pack(&file).unwrap();
    let start = "SELECT ?o ?s ?p WHERE { VALUES (?p ?o ?s) {
        (<urn:p> <urn:o> <urn:s>) (<urn:p> <urn:o> <urn:s>) } }";
    let follow = "CONSTRUCT { ?x <urn:next> <urn:end> . ?missing <urn:bad> ?x }
                  WHERE { <urn:s> <urn:p> ?x }";
    let read = "SELECT ?s ?p ?o WHERE { VALUES ?p { <urn:link> } ?s <urn:next> ?o }";
    let invalid = "SELECT ?s ?p ?o WHERE { VALUES (?s ?p ?o) {
        (<urn:s> <urn:p> <urn:o>) (UNDEF <urn:p> <urn:o>) } }";
    let query = "SELECT ?x WHERE { VALUES ?n { 1 2 } <urn:s> <urn:p> ?x .
                 ?x <urn:next> <urn:end> . ?x <urn:link> <urn:end> }";
    for engine in [&original, &loaded] {
        for view in [View::Asserted, View::Inferred, View::Closure] {
            let run = |chain: &[&str], rows, facts| {
                let queries: Vec<String> = chain.iter().map(|q| q.to_string()).collect();
                engine.query_with_derived(
                    query,
                    view,
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    &[],
                    DerivedOptions {
                        queries: &queries,
                        max_derived_facts: facts,
                        max_intermediate_rows: rows,
                    },
                )
            };
            let path = [start, follow, follow, read];
            check_iri_reply(
                &run(&path, 5, 3).unwrap(),
                view,
                query,
                "x",
                &["urn:o", "urn:o"],
            );
            check_iri_reply(
                &run(&[follow, start, read], 2, 1).unwrap(),
                view,
                query,
                "x",
                &[],
            );
            for (rows, facts, reason) in [(4, 3, "intermediate row"), (5, 2, "fact")] {
                assert_eq!(
                    run(&path, rows, facts).unwrap_err().to_string(),
                    format!("BUDGET_EXHAUSTED|derived query {reason} limit")
                );
            }
            // Invalid output must not expose even a complete earlier path.
            let late = [start, follow, follow, read, invalid];
            assert_eq!(
                run(&late, 7, 3).unwrap_err().to_string(),
                "INVALID_QUERY|derived query returned an unbound RDF term"
            );
            assert_eq!(
                run(&late, 4, 3).unwrap_err().to_string(),
                "BUDGET_EXHAUSTED|derived query intermediate row limit"
            );
            check_iri_reply(&engine.query(query, view).unwrap(), view, query, "x", &[]);
        }
    }
}

#[test]
fn construct_blank_identity_is_per_occurrence_and_per_query() {
    let dir = tempdir().unwrap();
    let mut src = input(dir.path());
    let rdf = "_:source <urn:p> <urn:o> .";
    fs::write(&src.path, rdf).unwrap();
    src.expected_sha256 = format!("{:x}", Sha256::digest(rdf));
    let (built, _) = OntologyEngine::build(&[src], "no-rules-v1", &[]).unwrap();
    let file = dir.path().join("template.pack");
    built.save_pack(&file).unwrap();
    let loaded = OntologyEngine::load_pack(&file).unwrap();
    let make = "CONSTRUCT { ?s <urn:via> _:k . _:k <urn:next> _:y . _:y <urn:to> ?o }
                WHERE { ?s <urn:p> ?o . VALUES ?n { 1 1 } }";
    let queries = [
        make.to_owned(),
        make.to_owned(),
        "CONSTRUCT { ?k <urn:copy> ?o } WHERE { ?k <urn:next> ?y . ?y <urn:to> ?o }".into(),
    ];
    let query = "SELECT ?s ?k ?y WHERE {
        ?s <urn:p> <urn:o> . ?s <urn:via> ?k .
        ?k <urn:next> ?y . ?y <urn:to> <urn:o> . ?k <urn:copy> <urn:o> }";
    for engine in [&built, &loaded] {
        for view in [View::Asserted, View::Closure, View::Inferred] {
            let run = |rows, facts| {
                engine.query_with_derived(
                    query,
                    view,
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    &[],
                    DerivedOptions {
                        queries: &queries,
                        max_derived_facts: facts,
                        max_intermediate_rows: rows,
                    },
                )
            };
            if view == View::Inferred {
                let empty: Value = serde_json::from_slice(&run(0, 0).unwrap()).unwrap();
                assert_eq!(empty["results"]["bindings"], serde_json::json!([]));
                continue;
            }
            // Two identical solutions per invocation, three statements each,
            // plus one copy per link. Blank labels need only agree within a reply.
            let result: Value = serde_json::from_slice(&run(16, 16).unwrap()).unwrap();
            let rows = result["results"]["bindings"].as_array().unwrap();
            assert_eq!(rows.len(), 4);
            let mut nodes = std::collections::HashSet::new();
            nodes.insert(rows[0]["s"]["value"].as_str().unwrap());
            for row in rows {
                assert_eq!(row["s"], rows[0]["s"]);
                assert_eq!(row["s"]["type"], "bnode");
                for column in ["k", "y"] {
                    assert_eq!(row[column]["type"], "bnode");
                    assert!(nodes.insert(row[column]["value"].as_str().unwrap()));
                }
            }
            for (rows, facts, reason) in [(15, 16, "intermediate row"), (16, 15, "fact")] {
                assert_eq!(
                    run(rows, facts).unwrap_err().to_string(),
                    format!("BUDGET_EXHAUSTED|derived query {reason} limit")
                );
            }
            assert!(!boolean(
                engine.query("ASK { ?s <urn:via> ?k }", view).unwrap()
            ));
        }
    }
}

#[test]
fn fresh_links_keep_all_32_scopes_and_prior_bindings() {
    let dir = tempdir().unwrap();
    let (original, _) = OntologyEngine::build(&[input(dir.path())], "no-rules-v1", &[]).unwrap();
    let path = dir.path().join("linked.pack");
    original.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    let mut queries = Vec::new();
    let mut pattern = String::from("?n0 <urn:paid> ?o . ");
    for i in 1..=32 {
        let body = if i == 1 {
            "?s <urn:paid> ?o . VALUES ?x { 1 1 }".to_owned()
        } else {
            format!("?s <urn:stage{}> ?o", i - 1)
        };
        // Repeat a template statement to separate the two budget totals.
        queries.push(format!(
            "CONSTRUCT {{ ?s <urn:hop> _:k . _:k <urn:stage{i}> ?o . _:k <urn:stage{i}> ?o }}
             WHERE {{ {body} }}"
        ));
        pattern.push_str(&format!(
            "?n{} <urn:hop> ?n{i} . ?n{i} <urn:stage{i}> ?o . ",
            i - 1
        ));
    }
    let query = format!("SELECT * WHERE {{ {pattern} }}");
    for engine in [&original, &loaded] {
        let run = |rows, facts| {
            engine.query_with_derived(
                &query,
                View::Closure,
                &BTreeMap::new(),
                &BTreeMap::new(),
                &[],
                DerivedOptions {
                    queries: &queries,
                    max_intermediate_rows: rows,
                    max_derived_facts: facts,
                },
            )
        };
        let reply: Value = serde_json::from_slice(&run(192, 128).unwrap()).unwrap();
        let bindings = reply["results"]["bindings"].as_array().unwrap();
        assert_eq!(bindings.len(), 2);
        let mut nodes = std::collections::HashSet::new();
        for row in bindings {
            assert_eq!(row["n0"]["value"], "urn:invoice");
            assert_eq!(row["o"]["value"], "urn:bank");
            for i in 1..=32 {
                let node = &row[format!("n{i}")];
                assert_eq!(node["type"], "bnode");
                assert!(nodes.insert(node["value"].as_str().unwrap()));
            }
        }
        for (rows, facts, limit) in [(191, 128, "intermediate row"), (192, 127, "fact")] {
            assert_eq!(
                run(rows, facts).unwrap_err().to_string(),
                format!("BUDGET_EXHAUSTED|derived query {limit} limit")
            );
        }
        assert!(!boolean(
            engine
                .query("ASK { ?s <urn:hop> ?o }", View::Closure)
                .unwrap()
        ));
    }
}

#[test]
fn mixed_select_keeps_blank_links_and_rejects_bad_rows_atomically() {
    let dir = tempdir().unwrap();
    let (original, _) = OntologyEngine::build(&[input(dir.path())], "no-rules-v1", &[]).unwrap();
    let path = dir.path().join("mixed.pack");
    original.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    let mut queries = Vec::new();
    let mut pattern = String::new();
    for i in 1..=16 {
        let body = if i == 1 {
            "VALUES (?s ?o) { (<urn:left> <urn:red>) (<urn:right> <urn:blue>) }".to_owned()
        } else {
            format!("?s <urn:copy{}> ?o", i - 1)
        };
        queries.push(format!(
            "CONSTRUCT {{ ?s <urn:hop> _:k . _:k <urn:tag{i}> ?o . ?missing <urn:bad> ?o }}
             WHERE {{ {body} }} ORDER BY ASC(?o)"
        ));
        queries.push(format!(
            "SELECT ?o ?s ?p WHERE {{ ?s <urn:tag{i}> ?o .
              VALUES ?p {{ <urn:copy{i}> <urn:copy{i}> }} }} ORDER BY DESC(?o)"
        ));
        pattern.push_str(&format!(
            "?n{} <urn:hop> ?n{i} . ?n{i} <urn:tag{i}> ?o . ?n{i} <urn:copy{i}> ?o . ",
            i - 1
        ));
    }
    let query = format!("SELECT * WHERE {{ {pattern} }}");
    for engine in [&original, &loaded] {
        for view in [View::Asserted, View::Inferred, View::Closure] {
            let run = |queries: &[String], rows, facts| {
                engine.query_with_derived(
                    &query,
                    view,
                    &BTreeMap::new(),
                    &BTreeMap::new(),
                    &[],
                    DerivedOptions {
                        queries,
                        max_intermediate_rows: rows,
                        max_derived_facts: facts,
                    },
                )
            };
            let reply: Value = serde_json::from_slice(&run(&queries, 128, 96).unwrap()).unwrap();
            let bindings = reply["results"]["bindings"].as_array().unwrap();
            assert_eq!(bindings.len(), 2);
            let mut nodes = std::collections::HashSet::new();
            let mut endpoints = Vec::new();
            for row in bindings {
                endpoints.push((
                    row["n0"]["value"].as_str().unwrap(),
                    row["o"]["value"].as_str().unwrap(),
                ));
                for i in 1..=16 {
                    let node = &row[format!("n{i}")];
                    assert_eq!(node["type"], "bnode");
                    assert!(nodes.insert(node["value"].as_str().unwrap()));
                }
            }
            endpoints.sort_unstable();
            assert_eq!(
                endpoints,
                [("urn:left", "urn:red"), ("urn:right", "urn:blue")]
            );
            for (rows, facts, limit) in [(127, 96, "intermediate row"), (128, 95, "fact")] {
                assert_eq!(
                    run(&queries, rows, facts).unwrap_err().to_string(),
                    format!("BUDGET_EXHAUSTED|derived query {limit} limit")
                );
            }
            let mut bad = queries.clone();
            for (body, reason) in [
                (
                    "?s <urn:tag16> ?o . VALUES ?p { <urn:copy16> UNDEF }",
                    "an unbound RDF term",
                ),
                (
                    "?p <urn:tag16> ?o . VALUES ?s { <urn:valid> }",
                    "an invalid RDF subject or predicate",
                ),
            ] {
                bad[31] = format!("SELECT ?s ?p ?o WHERE {{ {body} }}");
                assert_eq!(
                    run(&bad, 128, 96).unwrap_err().to_string(),
                    format!("INVALID_QUERY|derived query returned {reason}")
                );
            }
            bad.push(queries[0].clone());
            assert_eq!(
                run(&bad, 128, 96).unwrap_err().to_string(),
                "INVALID_REQUEST|at most 32 derived queries are allowed"
            );
            assert!(!boolean(
                engine.query("ASK { ?s <urn:hop> ?o }", view).unwrap()
            ));
        }
    }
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

#[test]
fn duplicate_documents_and_inferred_graph_catalog_survive_reload() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("facts.trig");
    let rdf = "<urn:source> { <urn:s> <urn:p> <urn:o> }";
    fs::write(&path, rdf).unwrap();
    let sources = ["a", "b", "c"].map(|document_id| Source {
        path: path.clone(),
        document_id: document_id.into(),
        format: "trig".into(),
        expected_sha256: format!("{:x}", Sha256::digest(rdf)),
        base_iri: None,
    });
    // Three provenance entries must fit even though there are only two quads.
    let mut copy = rule("p", "q");
    copy.body[0].insert(0, "<urn:source>".into());
    copy.head.insert(0, "<urn:derived>".into());
    let (engine, _) = OntologyEngine::build(&sources, "datalog-v1", &[copy]).unwrap();
    let file = dir.path().join("named.pack");
    engine.save_pack(&file).unwrap();
    let loaded = OntologyEngine::load_pack(&file).unwrap();
    for reader in [&engine, &loaded] {
        let pack = reader.pack();
        assert_eq!(pack.quad_count(), 2);
        let row = (0..2).find(|i| pack.is_asserted(*i)).unwrap();
        assert_eq!(pack.sources(row).unwrap(), &[0, 1, 2]);
        for (view, name) in [
            (View::Asserted, "urn:source"),
            (View::Inferred, "urn:derived"),
        ] {
            let bytes = reader
                .query("SELECT ?g WHERE { GRAPH ?g {} }", view)
                .unwrap();
            let result: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(
                result["results"]["bindings"],
                serde_json::json!([{"g":{"type":"uri","value":name}}])
            );
        }
    }
}

// Independent reference for the unary predicate-copy fragment. Compute graph
// reachability directly, with no Pack indexes, rule evaluator or query parser.
#[test]
fn public_views_match_reachability_before_and_after_reload() {
    use std::collections::{BTreeSet, VecDeque};
    let dir = tempdir().unwrap();
    // Reverse order, a diamond, a cycle and an unreachable component.
    let edges = [
        ("settled", "closed"),
        ("confirmed", "closed"),
        ("closed", "settled"),
        ("paid", "confirmed"),
        ("paid", "settled"),
        ("absent", "unreachable"),
    ];
    let mut reached = BTreeSet::new();
    let mut queue = VecDeque::from(["paid"]);
    while let Some(node) = queue.pop_front() {
        if reached.insert(node) {
            for (start, end) in edges {
                if node == start {
                    queue.push_back(end);
                }
            }
        }
    }
    assert_eq!(
        reached,
        BTreeSet::from(["paid", "confirmed", "settled", "closed"])
    );
    let rules: Vec<_> = edges
        .iter()
        .map(|&(from, to)| Rule {
            rule_id: format!("{from}-{to}"),
            ..rule(from, to)
        })
        .collect();
    let (original, stats) =
        OntologyEngine::build(&[input(dir.path())], "datalog-v1", &rules).unwrap();
    assert_eq!(stats.inferred_facts, 3);
    let file = dir.path().join("views.pack");
    original.save_pack(&file).unwrap();
    let loaded = OntologyEngine::load_pack(&file).unwrap();
    for engine in [&original, &loaded] {
        for view in [View::Asserted, View::Inferred, View::Closure] {
            for p in [
                "paid",
                "confirmed",
                "settled",
                "closed",
                "absent",
                "unreachable",
            ] {
                let visible = match view {
                    View::Asserted => p == "paid",
                    View::Inferred => p != "paid" && reached.contains(p),
                    View::Closure => reached.contains(p),
                };
                let construct = format!(
                    "CONSTRUCT {{ ?s <urn:seen> <urn:bank> }} WHERE {{ ?s <urn:{p}> <urn:bank> }}"
                );
                let output =
                    String::from_utf8(engine.derived_query(&construct, view).unwrap()).unwrap();
                assert_eq!(
                    output.contains("<urn:invoice> <urn:seen> <urn:bank>"),
                    visible,
                    "derived {p} {view:?}"
                );
                for who in ["invoice", "other"] {
                    let bindings = BTreeMap::from([("who".to_string(), format!("<urn:{who}>"))]);
                    let ask = format!("ASK {{ ?who <urn:{p}> <urn:bank> }}");
                    let reply = engine
                        .query_bound(&ask, view, &BTreeMap::new(), &bindings, &[])
                        .unwrap();
                    assert_eq!(
                        boolean(reply),
                        visible && who == "invoice",
                        "bound {who} {p} {view:?}"
                    );
                }
            }
        }
    }
}

#[test]
fn all_three_predicate_graphs_match_reachability() {
    let dir = tempdir().unwrap();
    let names = ["p0", "p1", "p2"];
    let edges = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];
    let inputs: Vec<_> = (1u8..8)
        .map(|mask| {
            let mut rdf = String::new();
            for (i, name) in names.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    rdf.push_str(&format!("<urn:item> <urn:{name}> <urn:object> .\n"));
                }
            }
            let document_id = format!("seed-{mask}.ttl");
            let path = dir.path().join(&document_id);
            fs::write(&path, &rdf).unwrap();
            Source {
                path,
                document_id,
                format: "turtle".into(),
                expected_sha256: format!("{:x}", Sha256::digest(rdf)),
                base_iri: None,
            }
        })
        .collect();
    for graph in 0u8..64 {
        let mut rules = Vec::new();
        let mut reach = [1u8, 2, 4];
        for (bit, &(from, to)) in edges.iter().enumerate() {
            if graph & (1 << bit) != 0 {
                rules.push(Rule {
                    rule_id: format!("edge-{from}-{to}"),
                    ..rule(names[from], names[to])
                });
                reach[from] |= 1 << to;
            }
        }
        // Warshall's algorithm is independent of rule order and delta scheduling.
        for k in 0..3 {
            let via = reach[k];
            for bits in &mut reach {
                if *bits & (1 << k) != 0 {
                    *bits |= via;
                }
            }
        }
        let mut closures = [0u8; 8];
        for (offset, input) in inputs.iter().enumerate() {
            let seed = offset + 1;
            let mut expected = 0u8;
            for (i, bits) in reach.iter().enumerate() {
                if seed & (1 << i) != 0 {
                    expected |= bits;
                }
            }
            let (engine, _) =
                OntologyEngine::build(std::slice::from_ref(input), "datalog-v1", &rules).unwrap();
            let pack = engine.pack();
            let mut actual = 0u8;
            let mut asserted = 0u8;
            for row in pack.statements() {
                let [g, s, p, o] = row.quad;
                assert_eq!(g, ontokiln_pack::v4::DEFAULT_GRAPH);
                assert_eq!(pack.term(s), Some("<urn:item>"));
                assert_eq!(pack.term(o), Some("<urn:object>"));
                let bit = match pack.term(p).unwrap() {
                    "<urn:p0>" => 1,
                    "<urn:p1>" => 2,
                    "<urn:p2>" => 4,
                    other => panic!("unexpected predicate {other}"),
                };
                actual |= bit;
                if row.asserted {
                    asserted |= bit;
                }
            }
            assert_eq!(
                (actual, asserted, pack.quad_count()),
                (expected, seed as u8, expected.count_ones() as usize),
                "graph={graph} seed={seed}"
            );
            for (subset, earlier) in closures[..seed].iter().enumerate() {
                if subset & seed == subset {
                    assert_eq!(
                        earlier & !actual,
                        0,
                        "graph={graph} subset={subset} seed={seed}"
                    );
                }
            }
            closures[seed] = actual;
        }
    }
}

#[test]
fn physical_rows_keep_their_own_assertion_and_sources() {
    use ontokiln_pack::v4::DEFAULT_GRAPH;
    let dir = tempdir().unwrap();
    let sources = [
        (
            "z",
            "<urn:s0> <urn:p> <urn:o> . <urn:s0> <urn:p> <urn:o> .
               <urn:s1> <urn:p> <urn:o> . <urn:s2> <urn:p> <urn:o> .",
        ),
        (
            "a",
            "<urn:s0> <urn:q> <urn:o> . <urn:s3> <urn:p> <urn:o> .
               <urn:g> { <urn:s0> <urn:p> <urn:o> }",
        ),
        ("m", "<urn:s0> <urn:p> <urn:o> . <urn:s4> <urn:p> <urn:o> ."),
    ]
    .map(|(doc, rdf)| {
        let path = dir.path().join(format!("{doc}.trig"));
        fs::write(&path, rdf).unwrap();
        Source {
            path,
            document_id: doc.into(),
            format: "trig".into(),
            expected_sha256: format!("{:x}", Sha256::digest(rdf)),
            base_iri: None,
        }
    });
    // Building from files supplies one source per occurrence. Re-materializing
    // an asserted Pack supplies a multi-document slice for the same quad.
    let rules = [rule("p", "q")];
    let (engine, _) = OntologyEngine::build(&sources, "datalog-v1", &rules).unwrap();
    let asserted = ontokiln_compiler::v4::compile_sources(&sources).unwrap();
    let (grouped, _) =
        ontokiln_compiler::v4_materialize::materialize(asserted, "datalog-v1", &rules).unwrap();
    let path = dir.path().join("rows.pack");
    engine.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    for pack in [engine.pack(), loaded.pack(), &grouped] {
        let id = |name: &str| pack.term_id(&format!("<urn:{name}>")).unwrap();
        let mut expected = BTreeMap::new();
        // The named copy has a different source. The asserted q for s0 is
        // also derivable and must keep only its own asserting document.
        expected.insert([id("g"), id("s0"), id("p"), id("o")], vec![1]);
        for (idx, docs) in [vec![0, 2], vec![0], vec![0], vec![1], vec![2]]
            .into_iter()
            .enumerate()
        {
            let quad = |p| [DEFAULT_GRAPH, id(&format!("s{idx}")), id(p), id("o")];
            expected.insert(quad("p"), docs);
            expected.insert(quad("q"), if idx == 0 { vec![1] } else { vec![] });
        }
        assert_eq!(pack.quad_count(), expected.len());
        for (row, (quad, docs)) in expected.into_iter().enumerate() {
            assert_eq!(pack.quad(row), Some(quad), "row {row}");
            assert_eq!(pack.is_asserted(row), !docs.is_empty(), "row {row}");
            assert_eq!(pack.sources(row), Some(docs.as_slice()), "row {row}");
        }
        assert_eq!(pack.sources(pack.quad_count()), None);
    }
}

#[test]
fn empty_document_keeps_its_slot_across_preparation_and_rule_remapping() {
    use ontokiln_compiler::v4::prepare_sources;
    use ontokiln_pack::v4::DEFAULT_GRAPH;
    let dir = tempdir().unwrap();
    let sources = [
        ("z", "<urn:s> <urn:p> <urn:o> . <urn:s> <urn:p> <urn:o> ."),
        ("empty", "# still a document\n"),
        (
            "a",
            "<urn:g> { <urn:s> <urn:p> <urn:o> }
               <urn:t> <urn:p> <urn:o> . <urn:s> <urn:p> <urn:o> .",
        ),
        ("last", "# no facts\n"),
    ]
    .map(|(doc, rdf)| {
        let path = dir.path().join(format!("{doc}.trig"));
        fs::write(&path, rdf).unwrap();
        Source {
            path,
            document_id: doc.into(),
            format: "trig".into(),
            expected_sha256: format!("{:x}", Sha256::digest(rdf)),
            base_iri: None,
        }
    });
    // Insert a new predicate before every original term. All ordinary IDs
    // move while the sentinel and document slots must stay in place.
    let rules = [rule("p", "0new")];
    let (direct, _) = OntologyEngine::build(&sources, "datalog-v1", &rules).unwrap();
    let prepared = prepare_sources(&sources[..2]).unwrap();
    let (split, _) =
        OntologyEngine::build_prepared(prepared, &sources[2..], "datalog-v1", &rules).unwrap();
    let path = dir.path().join("sources.pack");
    split.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    for engine in [&direct, &split, &loaded] {
        let pack = engine.pack();
        let docs: Vec<_> = pack
            .metadata()
            .documents
            .iter()
            .map(|d| d.document_id.as_str())
            .collect();
        assert_eq!(docs, ["z", "empty", "a", "last"]);
        let id = |t| pack.term_id(&format!("<urn:{t}>")).unwrap();
        assert_eq!(id("0new"), 0);
        let mut rows = BTreeMap::from([
            ([DEFAULT_GRAPH, id("s"), id("p"), id("o")], vec![0, 2]),
            ([DEFAULT_GRAPH, id("t"), id("p"), id("o")], vec![2]),
            ([id("g"), id("s"), id("p"), id("o")], vec![2]),
            ([DEFAULT_GRAPH, id("s"), id("0new"), id("o")], vec![]),
            ([DEFAULT_GRAPH, id("t"), id("0new"), id("o")], vec![]),
        ]);
        assert_eq!(pack.quad_count(), rows.len());
        for i in 0..pack.quad_count() {
            let quad = pack.quad(i).unwrap();
            let expected = rows.remove(&quad).expect("new or duplicate quad");
            assert_eq!(pack.sources(i), Some(expected.as_slice()), "{quad:?}");
            assert_eq!(pack.is_asserted(i), !expected.is_empty());
        }
    }
    // Duplicate names would make the document-to-index mapping ambiguous.
    let mut dup = sources[2].clone();
    dup.document_id = "empty".into();
    assert!(
        OntologyEngine::build_prepared(
            prepare_sources(&sources[..2]).unwrap(),
            &[dup],
            "datalog-v1",
            &rules
        )
        .is_err()
    );
}

#[test]
fn grouped_sources_stay_with_their_rows_when_constants_interleave() {
    use ontokiln_compiler::{v4::compile_sources, v4_materialize::materialize};
    use ontokiln_pack::v4::DEFAULT_GRAPH;
    let dir = tempdir().unwrap();
    let sources = [
        ("z", "<urn:s> <urn:d> <urn:b> . <urn:t> <urn:d> <urn:b> ."),
        ("a", "<urn:f> { <urn:s> <urn:d> <urn:b> }"),
        ("m", "<urn:s> <urn:d> <urn:b> . <urn:t> <urn:d> <urn:b> ."),
        ("n", "<urn:t> <urn:d> <urn:b> . <urn:t> <urn:d> <urn:b> ."),
    ]
    .map(|(document, text)| {
        let path = dir.path().join(format!("{document}.trig"));
        fs::write(&path, text).unwrap();
        Source {
            path,
            document_id: document.into(),
            format: "trig".into(),
            expected_sha256: format!("{:x}", Sha256::digest(text)),
            base_iri: None,
        }
    });
    // The new predicates sort before, between and after the original terms.
    // Use literal indices to keep the oracle independent of Pack term lookup.
    let rules = [rule("c", "z"), rule("a", "c"), rule("d", "a")];
    let (direct, _) = OntologyEngine::build(&sources, "datalog-v1", &rules).unwrap();
    let base = compile_sources(&sources).unwrap();
    let (again, _) = materialize(base, "datalog-v1", &rules).unwrap();
    let path = dir.path().join("grouped.pack");
    direct.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    for pack in [direct.pack(), &again, loaded.pack()] {
        assert_eq!(
            pack.terms(),
            [
                "<urn:a>", "<urn:b>", "<urn:c>", "<urn:d>", "<urn:f>", "<urn:s>", "<urn:t>",
                "<urn:z>"
            ]
        );
        let mut rows = BTreeMap::from([
            ([4, 5, 3, 1], vec![1]),
            ([DEFAULT_GRAPH, 5, 3, 1], vec![0, 2]),
            ([DEFAULT_GRAPH, 6, 3, 1], vec![0, 2, 3]),
        ]);
        for subject in [5, 6] {
            for predicate in [0, 2, 7] {
                rows.insert([DEFAULT_GRAPH, subject, predicate, 1], vec![]);
            }
        }
        for i in 0..pack.quad_count() {
            let q = pack.quad(i).unwrap();
            let expected = rows.remove(&q).expect("unexpected or repeated row");
            assert_eq!(pack.sources(i), Some(expected.as_slice()), "{q:?}");
            assert_eq!(pack.is_asserted(i), !expected.is_empty());
        }
        assert!(rows.is_empty());
        assert_eq!(pack.sources(pack.quad_count()), None);
    }
}

#[test]
fn inactive_body_and_head_constants_are_in_the_delivered_dictionary() {
    use ontokiln_pack::v4::DEFAULT_GRAPH;
    let dir = tempdir().unwrap();
    let text = "<urn:s> <urn:p> <urn:o> .";
    let path = dir.path().join("seed.ttl");
    fs::write(&path, text).unwrap();
    let sources = [Source {
        path,
        document_id: "seed".into(),
        format: "turtle".into(),
        expected_sha256: format!("{:x}", Sha256::digest(text)),
        base_iri: None,
    }];
    let row = |words: [&str; 4]| words.map(str::to_owned).to_vec();
    let rules = [Rule {
        rule_id: "never".into(),
        head: row(["<urn:a>", "?s", "<urn:z>", "<urn:y>"]),
        body: vec![
            row(["DEFAULT", "?s", "<urn:p>", "?o"]),
            row(["<urn:b>", "<urn:c>", "<urn:x>", "<urn:y>"]),
        ],
        filters: vec![],
    }];
    let (built, _) = OntologyEngine::build(&sources, "datalog-v1", &rules).unwrap();
    let path = dir.path().join("inactive.pack");
    built.save_pack(&path).unwrap();
    let restored = OntologyEngine::load_pack(&path).unwrap();
    for pack in [built.pack(), restored.pack()] {
        assert_eq!(
            pack.terms(),
            [
                "<urn:a>", "<urn:b>", "<urn:c>", "<urn:o>", "<urn:p>", "<urn:s>", "<urn:x>",
                "<urn:y>", "<urn:z>"
            ]
        );
        assert_eq!(pack.quad_count(), 1);
        assert_eq!(pack.quad(0), Some([DEFAULT_GRAPH, 5, 4, 3]));
        assert_eq!(pack.sources(0), Some([0].as_slice()));
        assert!(pack.is_asserted(0));
    }
}

#[test]
fn equal_keys_across_parallel_partitions_keep_flags_and_sources() {
    use ontokiln_pack::v4::{DEFAULT_GRAPH, Document, Metadata, PackV4, Statement};
    let mut metadata = Metadata::new("datalog-v1", true);
    for id in 0..4 {
        metadata.documents.push(Document {
            document_id: format!("d{id}"),
            sha256: "0".repeat(64),
            format: "turtle".into(),
            base_iri: None,
        });
    }
    // Object 2 is asserted only in graph 0. Object 1 sorts first by SPO,
    // but must come after the named graph in physical GSPO order.
    let mixed = [0, 4, 3, 2];
    let derived = [DEFAULT_GRAPH, 4, 3, 2];
    let explicit = [DEFAULT_GRAPH, 4, 3, 1];
    let terms = ["<urn:g>", "<urn:o1>", "<urn:o2>", "<urn:p>", "<urn:s>"].map(str::to_owned);
    let mut rows = Vec::new();
    for _ in 0..5000 {
        for (quad, sources) in [
            (explicit, vec![2]),
            (mixed, vec![3, 1]),
            (derived, vec![]),
            (mixed, vec![]),
            (mixed, vec![0, 1]),
        ] {
            rows.push(Statement {
                quad,
                asserted: !sources.is_empty(),
                sources,
            });
        }
    }
    for reverse in [false, true] {
        if reverse {
            rows.reverse();
        }
        let pack = PackV4::from_statements(terms.to_vec(), rows.clone(), metadata.clone()).unwrap();
        let dir = tempdir().unwrap();
        let path = dir.path().join("ties.pack");
        pack.save(&path).unwrap();
        for p in [pack, PackV4::load(&path).unwrap()] {
            assert_eq!(p.quad_count(), 3);
            for (i, (q, ids)) in [
                (mixed, vec![0, 1, 3]),
                (explicit, vec![2]),
                (derived, vec![]),
            ]
            .into_iter()
            .enumerate()
            {
                assert_eq!(p.quad(i), Some(q));
                assert_eq!(p.is_asserted(i), !ids.is_empty());
                assert_eq!(p.sources(i), Some(ids.as_slice()));
            }
        }
    }
}

#[test]
fn pack_ids_resolve_to_exact_words_and_document_names() {
    let dir = tempdir().unwrap();
    let sources = [
        ("乙", "<urn:g> { <urn:aA> <urn:p> <urn:甲> }"),
        ("empty", "# no facts\n"),
        ("甲", "<urn:甲> <urn:p> <urn:aA> ."),
    ]
    .map(|(doc, text)| {
        let path = dir.path().join(format!("{doc}.trig"));
        fs::write(&path, text).unwrap();
        Source {
            path,
            format: "trig".into(),
            document_id: doc.into(),
            expected_sha256: format!("{:x}", Sha256::digest(text)),
            base_iri: None,
        }
    });
    // Neither changing aA to aa nor swapping 乙 and 甲 breaks sort order,
    // ID bounds, or the number of rows. The rule adds two unused words.
    let (built, _) = OntologyEngine::build(&sources, "datalog-v1", &[rule("u", "v")]).unwrap();
    let path = dir.path().join("identity.pack");
    built.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    for engine in [&built, &loaded] {
        let pack = engine.pack();
        let words = [
            "<urn:aA>",
            "<urn:g>",
            "<urn:p>",
            "<urn:u>",
            "<urn:v>",
            "<urn:甲>",
        ];
        assert_eq!(pack.terms(), words);
        for (index, word) in words.into_iter().enumerate() {
            assert_eq!(pack.term(index as u32), Some(word));
            assert_eq!(pack.term_id(word), Some(index as u32));
        }
        let docs = &pack.metadata().documents;
        assert_eq!(
            docs.iter()
                .map(|d| d.document_id.as_str())
                .collect::<Vec<_>>(),
            ["乙", "empty", "甲"]
        );
        assert_eq!(pack.quad_count(), 2);
        for row in 0..2 {
            let [g, s, p, o] = pack.quad(row).unwrap();
            let [doc] = pack.sources(row).unwrap() else {
                panic!("expected one source")
            };
            let expected = match g {
                1 => (0, 2, 5, "乙"),
                ontokiln_pack::v4::DEFAULT_GRAPH => (5, 2, 0, "甲"),
                _ => panic!("unexpected graph"),
            };
            assert_eq!(
                (s, p, o, docs[*doc as usize].document_id.as_str()),
                expected
            );
        }
        for (subject, expected) in [("aA", true), ("aa", false)] {
            let query = format!("ASK {{ GRAPH <urn:g> {{ <urn:{subject}> <urn:p> <urn:甲> }} }}");
            assert_eq!(
                boolean(engine.query(&query, View::Asserted).unwrap()),
                expected
            );
        }
    }
}

fn check_iri_column(
    reader: &OntologyEngine,
    view: View,
    query: &str,
    col: &str,
    expected: &[&str],
) {
    let bytes = reader.query(query, view).unwrap();
    check_iri_reply(&bytes, view, query, col, expected);
}

fn check_iri_reply(bytes: &[u8], view: View, query: &str, col: &str, expected: &[&str]) {
    let res: Value = serde_json::from_slice(bytes).unwrap();
    let mut actual = res["results"]["bindings"].as_array().unwrap().clone();
    actual.sort_by_cached_key(Value::to_string);
    let mut rows: Vec<_> = expected
        .iter()
        .map(|name| serde_json::json!({(col): {"type": "uri", "value": name}}))
        .collect();
    rows.sort_by_cached_key(Value::to_string);
    assert_eq!(actual, rows, "{query} in {view:?}");
}

#[test]
fn mixed_graph_answers_preserve_view_scope_and_multiplicity() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("graphs.trig");
    let rdf = "<urn:s> <urn:p> <urn:o> .
               <urn:d> <urn:p> <urn:o> .
               <urn:a> { <urn:s> <urn:p> <urn:o> ; <urn:q> <urn:o> . }";
    fs::write(&path, rdf).unwrap();
    let source = Source {
        path,
        document_id: "unrelated".into(),
        format: "trig".into(),
        expected_sha256: format!("{:x}", Sha256::digest(rdf)),
        base_iri: None,
    };
    let copy = |from, to| {
        let mut r = rule(from, "p");
        r.rule_id = format!("copy-{to}");
        r.body[0].insert(0, "<urn:a>".into());
        r.head.insert(0, format!("<urn:{to}>"));
        r
    };
    // a/p is also derivable. Only b/p belongs to the inferred view.
    let rules = [copy("p", "b"), copy("q", "a")];
    let (engine, _) = OntologyEngine::build(&[source], "datalog-v1", &rules).unwrap();
    let file = dir.path().join("graphs.pack");
    engine.save_pack(&file).unwrap();
    let loaded = OntologyEngine::load_pack(&file).unwrap();
    for reader in [&engine, &loaded] {
        for (view, graphs, joined) in [
            (View::Asserted, vec!["urn:a"], vec!["urn:a"]),
            (View::Inferred, vec!["urn:b"], vec![]),
            (View::Closure, vec!["urn:a", "urn:b"], vec!["urn:a"]),
        ] {
            let check = |query: &str, col: &str, expected: &[&str]| {
                check_iri_column(reader, view, query, col, expected);
            };
            // Duplicate inputs multiply solutions. UNDEF permits a bind,
            // a missing graph or a conflicting object cannot contribute.
            let mut repeated = graphs.clone();
            if view != View::Inferred {
                repeated.extend(["urn:a", "urn:a"]);
            }
            check(
                "SELECT ?g WHERE {
                   VALUES (?g ?s ?p ?o) { (<urn:a> <urn:s> <urn:p> <urn:o>)
                                           (<urn:a> <urn:s> <urn:p> <urn:o>)
                                           (UNDEF <urn:s> <urn:p> UNDEF)
                                           (<urn:missing> UNDEF <urn:p> <urn:o>)
                                           (UNDEF <urn:s> <urn:p> <urn:missing>) }
                   GRAPH ?g { ?s ?p ?o }
                 }",
                "g",
                &repeated,
            );
            // The middle variable is absent from the Pack. It must survive a
            // second join, but never provide a row to a named graph.
            let assets: [String; 2] = [
                "CONSTRUCT { <urn:o> <urn:next> <urn:fresh> . <urn:s> <urn:p> <urn:o> } WHERE {}".into(),
                "CONSTRUCT { <urn:fresh> <urn:target> <urn:a>, <urn:b> . <urn:o> <urn:next> <urn:fresh> } WHERE {}".into(),
            ];
            let reordered = [assets[1].clone(), assets[0].clone(), assets[1].clone()];
            let chain = "SELECT ?g WHERE {
                           VALUES ?g { <urn:a> <urn:a> UNDEF }
                           GRAPH ?g { ?s <urn:p> ?o }
                           ?s <urn:p> ?o . ?o <urn:next> ?fresh . ?fresh <urn:target> ?g }";
            for queries in [assets.as_slice(), reordered.as_slice()] {
                let with_extra = |query: &str, expected: &[&str]| {
                    let bytes = reader
                        .query_with_derived(
                            query,
                            view,
                            &BTreeMap::new(),
                            &BTreeMap::new(),
                            &[],
                            DerivedOptions {
                                queries,
                                max_derived_facts: 10,
                                max_intermediate_rows: 10,
                            },
                        )
                        .unwrap();
                    check_iri_reply(&bytes, view, query, "g", expected);
                };
                with_extra(chain, &repeated);
                with_extra(&chain.replace("SELECT", "SELECT DISTINCT"), &graphs);
                with_extra("SELECT ?g WHERE { GRAPH ?g { ?o <urn:next> ?fresh } }", &[]);
                check(chain, "g", &[]);
            }
            check("SELECT ?g WHERE { GRAPH ?g {} }", "g", &graphs);
            check(
                "SELECT ?g WHERE { ?s <urn:p> <urn:o> . GRAPH ?g { ?s <urn:p> <urn:o> } }",
                "g",
                &graphs,
            );
            check(
                "SELECT ?g WHERE { GRAPH ?g { ?s <urn:p> ?o . ?s <urn:q> ?o } }",
                "g",
                &joined,
            );
            check(
                "SELECT ?s WHERE { GRAPH ?g { ?s <urn:p> ?o } }",
                "s",
                &vec!["urn:s"; graphs.len()],
            );
            check(
                "SELECT DISTINCT ?s WHERE { GRAPH ?g { ?s <urn:p> ?o } }",
                "s",
                &["urn:s"],
            );
            check("SELECT ?s WHERE { GRAPH ?s { ?s <urn:p> ?o } }", "s", &[]);
            check(
                "SELECT ?s WHERE { GRAPH <urn:b> { ?s <urn:q> ?o } }",
                "s",
                &[],
            );
            check(
                "SELECT ?s WHERE { GRAPH <urn:missing> { ?s <urn:p> ?o } }",
                "s",
                &[],
            );
            for name in ["urn:a", "urn:b"] {
                let q = format!("ASK {{ GRAPH <{name}> {{ <urn:s> <urn:p> <urn:o> }} }}");
                assert_eq!(
                    boolean(reader.query(&q, view).unwrap()),
                    graphs.contains(&name)
                );
            }
        }
    }
}

// Enumerate 2 graphs × 2 subjects × 2 predicates. The names are also
// subjects, so reusing a variable can succeed as well as fail.
#[test]
fn all_two_graph_views_match_independent_joins() {
    use std::collections::BTreeSet;

    let dir = tempdir().unwrap();
    let names = ["urn:a", "urn:b"];
    let rules = [("p", "urn:a", "urn:b"), ("q", "urn:b", "urn:a")].map(|(p, from, to)| {
        let mut r = rule(p, p);
        r.body[0].insert(0, format!("<{from}>"));
        r.head.insert(0, format!("<{to}>"));
        r
    });
    for mask in 0u16..256 {
        // Two fixed physical default rows also exercise SPO deduplication.
        let mut rdf = String::from("<urn:a> <urn:p> <urn:o> . <urn:b> <urn:q> <urn:o> .\n");
        let mut asserted = BTreeSet::new();
        let mut bit = 1u16;
        for g in names {
            for s in names {
                for p in ["p", "q"] {
                    if mask & bit != 0 {
                        asserted.insert((g, s, p));
                        rdf.push_str(&format!("<{g}> {{ <{s}> <urn:{p}> <urn:o> . }}\n"));
                    }
                    bit <<= 1;
                }
            }
        }
        // Neither rule can produce a new premise for either rule.
        let mut closed = asserted.clone();
        for s in names {
            if asserted.contains(&("urn:a", s, "p")) {
                closed.insert(("urn:b", s, "p"));
            }
            if asserted.contains(&("urn:b", s, "q")) {
                closed.insert(("urn:a", s, "q"));
            }
        }
        let inferred = closed.difference(&asserted).copied().collect();
        let path = dir.path().join("in.trig");
        fs::write(&path, &rdf).unwrap();
        let source = Source {
            path,
            document_id: "doc".into(),
            format: "trig".into(),
            expected_sha256: format!("{:x}", Sha256::digest(&rdf)),
            base_iri: None,
        };
        let (built, _) = OntologyEngine::build(&[source], "datalog-v1", &rules).unwrap();
        let file = dir.path().join(format!("{mask}.pack"));
        built.save_pack(&file).unwrap();
        let loaded = OntologyEngine::load_pack(&file).unwrap();
        for (view, rows) in [
            (View::Asserted, &asserted),
            (View::Inferred, &inferred),
            (View::Closure, &closed),
        ] {
            let mut catalog = BTreeSet::new();
            let mut same_term = Vec::new();
            let mut projected = Vec::new();
            let mut same_graph = Vec::new();
            let mut across = Vec::new();
            let mut mixed = Vec::new();
            let mut fixed = Vec::new();
            for &(g, s, p) in rows {
                catalog.insert(g);
                if p != "p" {
                    continue;
                }
                projected.push(s);
                if g == s {
                    same_term.push(s);
                }
                if g == "urn:b" {
                    fixed.push(s);
                }
                if rows.contains(&(g, s, "q")) {
                    same_graph.push(g);
                }
                // Separate graph variables multiply matches. A join
                // through the default union only checks existence.
                let mut default_q = s == "urn:b" && view != View::Inferred;
                for h in names {
                    if rows.contains(&(h, s, "q")) {
                        across.push(s);
                        default_q = true;
                    }
                }
                if default_q {
                    mixed.push(g);
                }
            }
            let unique = projected.iter().copied().collect::<BTreeSet<_>>();
            let cases = [
                ("?x WHERE { GRAPH ?x {} }", catalog.into_iter().collect()),
                ("?x WHERE { GRAPH ?x { ?x <urn:p> <urn:o> } }", same_term),
                ("?x WHERE { GRAPH ?g { ?x <urn:p> <urn:o> } }", projected),
                (
                    "?x WHERE { GRAPH ?x { ?s <urn:p> ?o . ?s <urn:q> ?o } }",
                    same_graph,
                ),
                (
                    "?x WHERE { GRAPH ?g { ?x <urn:p> ?o } GRAPH ?h { ?x <urn:q> ?o } }",
                    across,
                ),
                (
                    "?x WHERE { ?s <urn:q> ?o . GRAPH ?x { ?s <urn:p> ?o } }",
                    mixed,
                ),
                ("?x WHERE { GRAPH <urn:b> { ?x <urn:p> ?o } }", fixed),
                (
                    "DISTINCT ?x WHERE { GRAPH ?g { ?x <urn:p> ?o } }",
                    unique.into_iter().collect(),
                ),
            ];
            for (selection, expected) in cases {
                let query = format!("SELECT {selection} # mask {mask}");
                for reader in [&built, &loaded] {
                    check_iri_column(reader, view, &query, "x", &expected);
                }
            }
        }
    }
}

fn check_integer_facts(engine: &OntologyEngine) {
    use ontokiln_pack::v4::DEFAULT_GRAPH;
    let pack = engine.pack();
    assert_eq!(
        pack.terms(),
        [
            r#""9223372036854775808"^^<http://www.w3.org/2001/XMLSchema#integer>"#,
            "<urn:a>",
            "<urn:b>",
            "<urn:c>",
            "<urn:derived>",
            "<urn:g>",
            "<urn:input>",
        ]
    );
    // The graph in the first column is independent of the document slots.
    // A three-column rule reads only the physical default graph.
    let [n, a, b, c, derived, g, input] = [0, 1, 2, 3, 4, 5, 6];
    let rows = [
        ([g, c, input, n], &[1][..]),
        ([DEFAULT_GRAPH, a, derived, n], &[]),
        ([DEFAULT_GRAPH, a, input, n], &[0]),
        ([DEFAULT_GRAPH, b, derived, n], &[]),
        ([DEFAULT_GRAPH, b, input, n], &[0]),
    ];
    assert_eq!(pack.quad_count(), rows.len());
    for (row, (quad, sources)) in rows.into_iter().enumerate() {
        assert_eq!(pack.quad(row), Some(quad));
        assert_eq!(pack.is_asserted(row), !sources.is_empty());
        assert_eq!(pack.sources(row), Some(sources));
    }
    for (view, expected) in [
        (View::Asserted, &[0, 2, 4][..]),
        (View::Inferred, &[1, 3]),
        (View::Closure, &[0, 1, 2, 3, 4]),
    ] {
        let mut actual: Vec<_> = pack
            .matching(None, None, None, None, view)
            .map(|(row, quad)| {
                assert_eq!(quad, rows[row].0);
                row
            })
            .collect();
        actual.sort_unstable();
        assert_eq!(actual, expected, "{view:?}");
    }
}

fn check_integer_query(engine: &OntologyEngine) {
    let query = "SELECT (?n + 1 AS ?next) WHERE { ?s <urn:derived> ?n FILTER(BOUND(?enabled)) }";
    let enabled = BTreeMap::from([("enabled".into(), "<urn:on>".into())]);
    let row = json!({"next": {
        "type": "literal", "datatype": "http://www.w3.org/2001/XMLSchema#integer",
        "value": "9223372036854775809"
    }});
    for (view, count) in [(View::Asserted, 0), (View::Inferred, 2), (View::Closure, 2)] {
        for (bindings, copies) in [(&enabled, count), (&BTreeMap::new(), 0)] {
            let reply = engine
                .query_bound(query, view, &BTreeMap::new(), bindings, &[])
                .unwrap();
            let answer: Value = serde_json::from_slice(&reply).unwrap();
            assert_eq!(answer["head"]["vars"], json!(["next"]));
            assert_eq!(
                answer["results"]["bindings"],
                Value::Array(vec![row.clone(); copies]),
                "{view:?}, {bindings:?}"
            );
        }
    }
}

fn check_integer_shape(engine: &OntologyEngine, shapes: &[Source], missing: &str) {
    let violation = json!({
        "focus_node": missing, "focus_term": format!("<{missing}>"),
        "path": "<urn:derived>", "message": "missing copy",
        "source_shape": "urn:copy", "shape_ref": "urn:copy",
        "source_constraint_component": "http://www.w3.org/ns/shacl#HasValueConstraintComponent"
    });
    for (focus, nodes, violations) in [
        (Some("<urn:a>"), vec!["<urn:a>"], vec![]),
        (
            Some("<urn:b>"),
            vec!["<urn:b>"],
            if missing == "urn:b" {
                vec![violation.clone()]
            } else {
                vec![]
            },
        ),
        (
            Some("<urn:c>"),
            vec!["<urn:c>"],
            if missing == "urn:c" {
                vec![violation.clone()]
            } else {
                vec![]
            },
        ),
        (None, vec!["<urn:a>", "<urn:b>", "<urn:c>"], vec![violation]),
    ] {
        let report = engine
            .validate_shape_sources(shapes, None, focus, 64)
            .unwrap();
        assert_eq!(
            report,
            json!({
                "checked_shapes": 1, "conforms": violations.is_empty(), "violations": violations.len(),
                "report": {
                    "conforms": violations.is_empty(), "violations": violations,
                    "target_count": nodes.len(),
                    "coverage": [{"shape": "urn:copy", "target_count": nodes.len(), "focus_nodes": nodes}],
                    "kernel": ontokiln::identity::kernel(),
                    "engine": {"name": "ontokiln-rust-shacl", "version": env!("CARGO_PKG_VERSION")}
                }
            })
        );
    }
}

#[test]
fn inferred_integer_bindings_survive_manifest_delivery() {
    use ontokiln_pack::v4::PackV4;
    let dir = tempdir().unwrap();
    let source = |name: &str, format: &str, rdf: &str| {
        let path = dir.path().join(name);
        fs::write(&path, rdf).unwrap();
        Source {
            path,
            document_id: name.into(),
            format: format.into(),
            expected_sha256: format!("{:x}", Sha256::digest(rdf)),
            base_iri: None,
        }
    };
    let sources = [
        source(
            "input",
            "turtle",
            "<urn:a> <urn:input> 9223372036854775808 .\n<urn:b> <urn:input> 9223372036854775808 .\n",
        ),
        source(
            "decoy",
            "trig",
            "<urn:g> { <urn:c> <urn:input> 9223372036854775808 . }",
        ),
    ];
    // SHACL sees all three subjects in the union, including the named graph.
    let shapes = [source(
        "shapes",
        "turtle",
        r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:copy> a sh:PropertyShape ; sh:targetSubjectsOf <urn:input> ;
            sh:path <urn:derived> ; sh:hasValue 9223372036854775808 ; sh:message "missing copy" .
    "#,
    )];
    let (built, stats) =
        OntologyEngine::build(&sources, "datalog-v1", &[rule("input", "derived")]).unwrap();
    assert_eq!((stats.explicit_facts, stats.inferred_facts), (3, 2));
    let check = |engine: &OntologyEngine| {
        check_integer_facts(engine);
        check_integer_query(engine);
        check_integer_shape(engine, &shapes, "urn:c");
    };
    check(&built);
    let pack = dir.path().join("integers.pack");
    built.save_pack(&pack).unwrap();
    let compiler = ontokiln::identity::kernel();
    let describe = |path: &Path| {
        serde_json::to_value(ontokiln::artifact::describe_pack(path, &compiler).unwrap()).unwrap()
    };
    let manifest = describe(&pack);
    let original = built.pack();
    let bytes = fs::read(&pack).unwrap();
    assert_eq!(
        manifest["pack"],
        json!({
            "bytes": bytes.len(), "sha256": format!("{:x}", Sha256::digest(&bytes))
        })
    );
    assert_eq!(manifest["metadata"], json!(original.metadata()));
    assert_eq!(manifest["metadata"]["profile_id"], "datalog-v1");
    assert_eq!(manifest["metadata"]["fixpoint_reached"], true);
    assert_eq!(
        manifest["metadata"]["documents"],
        json!([
            {"document_id": "input", "format": "turtle", "sha256": sources[0].expected_sha256},
            {"document_id": "decoy", "format": "trig", "sha256": sources[1].expected_sha256},
        ])
    );
    let loaded = OntologyEngine::load_pack_with_manifest(&pack, &manifest).unwrap();
    assert_eq!(built.pack().metadata(), loaded.pack().metadata());
    check(&loaded);

    // Re-encode with the inferred subject b replaced by c. The substitute
    // passes its own checksum and yields the same two projected answers.
    // The original trusted manifest must reject the changed bytes.
    let mut rows: Vec<_> = original.statements().collect();
    let inferred_b = rows
        .iter_mut()
        .find(|r| !r.asserted && original.term(r.quad[1]) == Some("<urn:b>"))
        .unwrap();
    inferred_b.quad[1] = original.term_id("<urn:c>").unwrap();
    let other = dir.path().join("substitute.pack");
    PackV4::from_statements(original.terms().to_vec(), rows, original.metadata().clone())
        .unwrap()
        .save(&other)
        .unwrap();
    let substituted = describe(&other);
    assert_eq!(manifest["metadata"], substituted["metadata"]);
    assert_eq!(manifest["pack"]["bytes"], substituted["pack"]["bytes"]);
    assert_ne!(manifest["pack"]["sha256"], substituted["pack"]["sha256"]);
    let error = OntologyEngine::load_pack_with_manifest(&other, &manifest)
        .err()
        .expect("substitute accepted");
    assert_eq!(
        error.to_string(),
        "PACK_MANIFEST_MISMATCH|Pack bytes or digest differ"
    );
    let untrusted = OntologyEngine::load_pack_with_manifest(&other, &substituted).unwrap();
    check_integer_query(&untrusted);
    check_integer_shape(&untrusted, &shapes, "urn:b");

    let mut wrong = manifest;
    wrong["pack"]["sha256"] = Value::String("0".repeat(64));
    assert!(OntologyEngine::load_pack_with_manifest(&pack, &wrong).is_err());
}

#[test]
fn sparse_rule_seeds_keep_head_novelty_graphs_and_inactive_sources() {
    use ontokiln_compiler::v4::{BuildPhase, prepare_sources};
    use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4, Statement};
    let dir = tempdir().unwrap();
    let sources = [
        (
            "one",
            ":x :p :a . :y :p :b . :x :q :a . :x :z :a, :a, :b, :c . :x :a :d .",
        ),
        ("two", ":x :z :a . :g { :x :z :a . :y :q :b . }"),
    ]
    .map(|(doc, body)| {
        let path = dir.path().join(doc);
        let rdf = format!("@prefix : <urn:> . {body}");
        fs::write(&path, &rdf).unwrap();
        Source {
            path,
            document_id: doc.into(),
            format: "trig".into(),
            expected_sha256: format!("{:x}", Sha256::digest(rdf)),
            base_iri: None,
        }
    });
    let mut phases = Vec::new();
    let (pack, stats) = prepare_sources(&sources)
        .unwrap()
        .build_observed(&[], "datalog-v1", &[rule("p", "q")], |p| phases.push(p))
        .unwrap();
    assert_eq!(
        phases,
        [
            BuildPhase::Normalize,
            BuildPhase::Materialize,
            BuildPhase::Pack
        ]
    );
    assert_eq!(
        (
            stats.explicit_facts,
            stats.inferred_facts,
            stats.fixpoint_iterations
        ),
        (9, 1, 2)
    );
    let id = |name: &str| pack.term_id(&format!("<urn:{name}>")).unwrap();
    let d = DEFAULT_GRAPH;
    let expected = [
        (d, "x", "p", "a", vec![0]),
        (d, "y", "p", "b", vec![0]),
        (d, "x", "q", "a", vec![0]),
        (d, "x", "z", "a", vec![0, 1]),
        (d, "x", "z", "b", vec![0]),
        (d, "x", "z", "c", vec![0]),
        (d, "x", "a", "d", vec![0]),
        (id("g"), "x", "z", "a", vec![1]),
        (id("g"), "y", "q", "b", vec![1]),
        (d, "y", "q", "b", vec![]),
    ]
    .map(|(graph, s, p, o, sources)| Statement {
        quad: [graph, id(s), id(p), id(o)],
        asserted: !sources.is_empty(),
        sources,
    });
    let reference = PackV4::from_statements(
        pack.terms().to_vec(),
        expected.to_vec(),
        pack.metadata().clone(),
    )
    .unwrap();
    let actual = dir.path().join("actual.pack");
    let known = dir.path().join("known.pack");
    reference.save(&known).unwrap();
    pack.save(&actual).unwrap();
    assert_eq!(fs::read(known).unwrap(), fs::read(&actual).unwrap());
    let reloaded = PackV4::load(&actual).unwrap();
    assert!(reloaded.statements().eq(reference.statements()));

    // A variable body may read the apparently inactive z. A variable head
    // may produce a predicate already present outside all fixed bodies.
    let mut wildcard = rule("p", "seen");
    wildcard.body[0][1] = "?predicate".into();
    let (all, stats) = prepare_sources(&sources)
        .unwrap()
        .build(&[], "datalog-v1", &[wildcard])
        .unwrap();
    assert_eq!((stats.explicit_facts, stats.inferred_facts), (9, 5));
    let seen = all.term_id("<urn:seen>").unwrap();
    assert_eq!(
        all.union_triples(None, Some(seen), None, View::Inferred)
            .count(),
        5
    );
    let mut dynamic = rule("p", "q");
    dynamic.body[0][2] = "?predicate".into();
    dynamic.head = vec!["?s".into(), "?predicate".into(), "<urn:d>".into()];
    let (_, stats) = prepare_sources(&sources)
        .unwrap()
        .build(&[], "datalog-v1", &[dynamic])
        .unwrap();
    assert_eq!((stats.explicit_facts, stats.inferred_facts), (9, 1));
    let mut failed = Vec::new();
    assert!(
        prepare_sources(&sources)
            .unwrap()
            .build_observed(&[], "no-rules-v1", &[rule("p", "q")], |p| failed.push(p))
            .is_err()
    );
    assert_eq!(failed, [BuildPhase::Normalize, BuildPhase::Materialize]);
}

#[test]
fn sorted_compaction_rejects_malformed_rows_before_they_can_merge() {
    use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement};
    let terms = vec!["<urn:a>".to_owned(), "<urn:b>".to_owned()];
    let row = Statement {
        quad: [DEFAULT_GRAPH, 0, 1, 0],
        asserted: true,
        sources: vec![],
    };
    let other = Statement {
        quad: [DEFAULT_GRAPH, 1, 1, 0],
        ..row.clone()
    };
    let mut metadata = Metadata::new("datalog-v1", true);
    metadata.documents.push(ontokiln_pack::v4::Document {
        document_id: "doc".into(),
        sha256: "0".repeat(64),
        format: "trig".into(),
        base_iri: None,
    });
    let check = |rows: Vec<Statement>| {
        PackV4::from_sorted_statements(terms.clone(), rows.into_iter(), metadata.clone())
    };
    assert!(check(vec![row.clone(), other.clone()]).is_ok());
    assert!(check(vec![other.clone(), row.clone()]).is_err());
    for invalid in [
        Statement {
            asserted: false,
            sources: vec![0],
            ..row.clone()
        },
        Statement {
            sources: vec![1],
            ..row.clone()
        },
        Statement {
            quad: [DEFAULT_GRAPH, 0, 7, 0],
            ..row.clone()
        },
    ] {
        assert!(check(vec![row.clone(), invalid, other.clone()]).is_err());
    }
}
