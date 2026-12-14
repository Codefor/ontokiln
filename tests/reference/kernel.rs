//! Compare the public engine with the ungrounded Lean program, preserving
//! duplicate solutions as well as projected variables that remain unbound.
use super::{cell, query, source};
use ontokiln::engine::{DerivedOptions, OntologyEngine};
use ontokiln_compiler::v4_materialize::{Filter, Rule};
use ontokiln_pack::v4::View;
use serde_json::Value;
use std::{collections::BTreeMap, path::Path};
use tempfile::tempdir;

fn recursive() -> Vec<Rule> {
    let atom =
        |s: &str, p: &str, o: &str| vec![format!("?{s}"), format!("<urn:{p}>"), format!("?{o}")];
    vec![
        Rule {
            rule_id: "loop".into(),
            head: atom("x", "loop", "x"),
            body: vec![atom("x", "r", "x")],
            filters: vec![],
        },
        Rule {
            rule_id: "step".into(),
            head: atom("x", "r", "z"),
            body: vec![atom("x", "r", "y"), atom("y", "p", "z")],
            filters: vec![
                Filter {
                    op: "isResource".into(),
                    var: "?y".into(),
                },
                Filter {
                    op: "isIRI".into(),
                    var: "?z".into(),
                },
            ],
        },
        Rule {
            rule_id: "base".into(),
            head: atom("x", "r", "y"),
            body: vec![atom("x", "p", "y")],
            filters: vec![],
        },
    ]
}

fn bindings(rows: &[Value], cols: &str) -> String {
    cell(
        rows.iter()
            .map(|row| {
                let mut out = String::new();
                for key in cols.split_whitespace() {
                    if let Some(term) = row.get(key) {
                        let value = term["value"].as_str().unwrap();
                        if key == "n" {
                            assert_eq!(
                                term["datatype"],
                                "http://www.w3.org/2001/XMLSchema#integer"
                            );
                            out.push_str(value);
                        } else {
                            assert_eq!(term["type"], "uri");
                            let name = value.strip_prefix("urn:").unwrap();
                            assert!(matches!(name, "a" | "b" | "c"));
                            out.push_str(name);
                        }
                    } else {
                        out.push('_');
                    }
                }
                out
            })
            .collect(),
    )
}

fn check_queries(e: &OntologyEngine, expected: &[&str]) {
    let cases = [
        ("x y", "SELECT ?x ?y WHERE { ?x <urn:r> ?y }"),
        ("x", "SELECT ?x WHERE { ?x <urn:loop> ?x }"),
        (
            "x z",
            "SELECT ?x ?z WHERE { ?x <urn:p> ?y . ?y <urn:p> ?z }",
        ),
        (
            "x z",
            "SELECT ?x ?z WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:p> ?z } }",
        ),
        (
            "x y",
            "SELECT ?x ?y WHERE { ?x <urn:p> ?y MINUS { ?y <urn:p> ?z } }",
        ),
        (
            "x y",
            "SELECT ?x ?y WHERE { VALUES ?x { <urn:a> <urn:a> <urn:b> } LATERAL { OPTIONAL { ?x <urn:p> ?y } } }",
        ),
        (
            "x",
            "SELECT DISTINCT ?x WHERE { { ?x <urn:p> ?y } UNION { ?y <urn:p> ?z } }",
        ),
    ];
    for (i, (cols, q)) in cases.into_iter().enumerate() {
        assert_eq!(
            bindings(&query(e, View::Closure, q), cols),
            expected[i + 1],
            "mask {} {q}",
            expected[0]
        );
    }
    let q = "SELECT ?x ?y WHERE { ?x <urn:t> ?y }";
    let bytes = e
        .query_with_derived(
            q,
            View::Closure,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &[],
            DerivedOptions {
                queries: &["CONSTRUCT { ?x <urn:t> ?y } WHERE { ?x <urn:r> ?y }".into()],
                max_derived_facts: 9,
                max_intermediate_rows: 9,
            },
        )
        .unwrap();
    let rows: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(
        bindings(rows["results"]["bindings"].as_array().unwrap(), "x y"),
        expected[8],
        "overlay {}",
        expected[0]
    );
    assert!(query(e, View::Closure, q).is_empty());
    let groups = query(
        e,
        View::Closure,
        "SELECT ?x (COUNT(?y) AS ?n) WHERE { ?x <urn:p> ?y } GROUP BY ?x",
    );
    assert_eq!(
        bindings(&groups, "x n"),
        expected[9],
        "group {}",
        expected[0]
    );
}

fn check_paths(dir: &Path, e: &OntologyEngine, expected: &[&str]) {
    let paths = [
        ("( <urn:p> <urn:p> )", "c"),
        ("[ sh:inversePath <urn:p> ]", "c"),
        (
            "[ sh:alternativePath ( <urn:p> [ sh:inversePath <urn:p> ] ) ]",
            "b",
        ),
        ("[ sh:zeroOrOnePath <urn:p> ]", "a"),
        ("[ sh:zeroOrMorePath <urn:p> ]", "c"),
        ("[ sh:oneOrMorePath <urn:p> ]", "a"),
        ("<urn:r>", "c"),
    ];
    let mut shapes = String::from("@prefix sh: <http://www.w3.org/ns/shacl#> .\n");
    for (i, (p, o)) in paths.iter().enumerate() {
        shapes.push_str(&format!("<urn:shape{i}> a sh:PropertyShape; sh:targetNode <urn:a>; sh:path {p}; sh:hasValue <urn:{o}> .\n"));
    }
    let report = e
        .validate_shape_sources(&[source(dir, "shapes", &shapes)], None, None, 64)
        .unwrap();
    assert_eq!(report["report"]["target_count"], paths.len());
    let mut actual = vec!['1'; paths.len()];
    for row in report["report"]["violations"].as_array().unwrap() {
        let i = row["source_shape"]
            .as_str()
            .unwrap()
            .strip_prefix("urn:shape")
            .unwrap()
            .parse::<usize>()
            .unwrap();
        assert_eq!(actual[i], '1', "duplicate violation {row}");
        actual[i] = '0';
    }
    assert_eq!(
        actual.into_iter().collect::<String>(),
        expected[10],
        "paths {} {report}",
        expected[0]
    );
}

#[test]
fn recursive_rules_bags_and_paths_match_reference() {
    let program = recursive();
    let mut count = 0;
    for line in include_str!("../fixtures/kernel-reference.tsv").lines() {
        let fields: Vec<_> = line.split('\t').collect();
        assert_eq!(fields.len(), 11);
        let mask = fields[0].parse::<usize>().unwrap();
        assert_eq!(count, mask);
        let dir = tempdir().unwrap();
        let mut graph = String::new();
        for (i, (s, o)) in [
            ("a", "b"),
            ("b", "a"),
            ("a", "c"),
            ("b", "c"),
            ("c", "c"),
            ("c", "a"),
        ]
        .iter()
        .enumerate()
        {
            if mask & (1 << i) != 0 {
                graph.push_str(&format!("<urn:{s}> <urn:p> <urn:{o}> .\n"));
            }
        }
        let (engine, _) = OntologyEngine::build(
            &[source(dir.path(), "graph", &graph)],
            "datalog-v1",
            &program,
        )
        .unwrap();
        let path = dir.path().join("image.pack");
        engine.save_pack(&path).unwrap();
        let loaded = OntologyEngine::load_pack(&path).unwrap();
        for e in [&engine, &loaded] {
            check_queries(e, &fields);
            check_paths(dir.path(), e, &fields);
        }
        count += 1;
    }
    assert_eq!(count, 64);
}

#[test]
fn profiles_produce_exactly_the_reference_consequences() {
    let data = r#"
        @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
        @prefix owl: <http://www.w3.org/2002/07/owl#> .
        <urn:a> <urn:p> <urn:b> .
        <urn:p> rdfs:domain <urn:C>; owl:inverseOf <urn:q> .
    "#;
    let mut profiles = Vec::new();
    for line in include_str!("../fixtures/profile-reference.tsv").lines() {
        let (profile, expected) = line.split_once('\t').unwrap();
        profiles.push(profile);
        let dir = tempdir().unwrap();
        let (built, _) =
            OntologyEngine::build(&[source(dir.path(), "A", data)], profile, &[]).unwrap();
        let path = dir.path().join("profiles.pack");
        built.save_pack(&path).unwrap();
        let loaded = OntologyEngine::load_pack(&path).unwrap();
        for engine in [&built, &loaded] {
            let rows = query(engine, View::Inferred, "SELECT ?s ?p ?o WHERE { ?s ?p ?o }");
            let triples = rows
                .iter()
                .map(|r| {
                    ["s", "p", "o"]
                        .map(|k| {
                            assert_eq!(r[k]["type"], "uri");
                            r[k]["value"].as_str().unwrap()
                        })
                        .join(" ")
                })
                .collect();
            assert_eq!(cell(triples), expected, "{profile}");
        }
    }
    assert_eq!(
        profiles,
        [
            "no-rules-v1",
            "datalog-v1",
            "rdfs-supported-v1",
            "rdfs-property-chain-v1"
        ]
    );
}

/// Same two outcomes as RDF.DatalogCases.bad_after_closure. Only the
/// newly derived q row can put a literal in subject position.
#[test]
fn invalid_head_after_a_delta_is_rejected_unless_filtered() {
    let dir = tempdir().unwrap();
    let input = [source(dir.path(), "input", r#"<urn:a> <urn:p> "text" ."#)];
    let atom = |p: &str| vec!["<urn:a>".into(), format!("<urn:{p}>"), "?x".into()];
    let mut program = [
        Rule {
            rule_id: "reverse".into(),
            head: vec!["?x".into(), "<urn:r>".into(), "?x".into()],
            body: vec![atom("q")],
            filters: vec![],
        },
        Rule {
            rule_id: "copy".into(),
            head: atom("q"),
            body: vec![atom("p")],
            filters: vec![],
        },
    ];
    let Err(error) = OntologyEngine::build(&input, "datalog-v1", &program) else {
        panic!("accepted a literal subject in round two");
    };
    assert!(
        format!("{error:#}").contains("derived quad has invalid RDF term kinds"),
        "{error:#}"
    );
    program[0].filters.push(Filter {
        op: "isResource".into(),
        var: "?x".into(),
    });
    let (engine, _) = OntologyEngine::build(&input, "datalog-v1", &program).unwrap();
    let rows = query(
        &engine,
        View::Inferred,
        "SELECT ?s ?p ?o WHERE { ?s ?p ?o }",
    );
    assert_eq!(rows.len(), 1);
    assert_eq!(rows[0]["s"]["value"], "urn:a");
    assert_eq!(rows[0]["p"]["value"], "urn:q");
    assert_eq!(rows[0]["o"]["type"], "literal");
    assert_eq!(rows[0]["o"]["value"], "text");
}

/// The head introduces a key before all existing IRIs. A repeated variable
/// eliminates the decoy, while the last slot selects values by RDF kind.
/// Moving a filter to slot zero tests the graph instead of the object.
#[test]
fn new_constants_keep_slots_and_graphs_after_delivery() {
    let dir = tempdir().unwrap();
    let input = [source(
        dir.path(),
        "data.trig",
        r#"
        <urn:s> <urn:p> <urn:s> ; <urn:q> "text", <urn:x> .
        <urn:g> {
          <urn:s> <urn:p> <urn:s> ; <urn:q> "text", <urn:y> .
          <urn:w> <urn:p> <urn:s> ; <urn:q> "decoy" .
        }
    "#,
    )];
    for (op, expected) in [
        ("isLiteral", vec!["text"]),
        ("isIRI", vec!["urn:x", "urn:y"]),
        ("isResource", vec!["urn:x", "urn:y"]),
    ] {
        let atom =
            |p: &str, o: &str| vec!["?g".into(), "?s".into(), format!("<urn:{p}>"), o.into()];
        let program = [Rule {
            rule_id: "joined".into(),
            head: atom("a", "?value"),
            body: vec![atom("p", "?s"), atom("q", "?value"), atom("p", "?s")],
            filters: vec![Filter {
                op: op.into(),
                var: "?value".into(),
            }],
        }];
        let (engine, _) = OntologyEngine::build(&input, "datalog-v1", &program).unwrap();
        let path = dir.path().join(format!("{op}.pack"));
        engine.save_pack(&path).unwrap();
        let restored = OntologyEngine::load_pack(&path).unwrap();
        for e in [&engine, &restored] {
            let q = "SELECT ?s ?v WHERE { ?s <urn:a> ?v } ORDER BY ?v";
            assert!(query(e, View::Asserted, q).is_empty());
            for view in [View::Closure, View::Inferred] {
                let rows = query(e, view, q);
                assert_eq!(rows.len(), expected.len(), "{op} {rows:?}");
                for (r, v) in rows.iter().zip(&expected) {
                    assert_eq!(r["s"]["value"], "urn:s");
                    assert_eq!(r["v"]["type"], if *v == "text" { "literal" } else { "uri" });
                    assert_eq!(r["v"]["value"], *v);
                }
                let named = query(
                    e,
                    view,
                    "SELECT ?g ?v WHERE { GRAPH ?g { <urn:s> <urn:a> ?v } }",
                );
                assert_eq!(named.len(), 1);
                assert_eq!(named[0]["g"]["value"], "urn:g");
                assert_eq!(named[0]["v"]["value"], *expected.last().unwrap());
            }
            assert_eq!(
                e.pack()
                    .union_triples(None, None, None, View::Asserted)
                    .count(),
                6
            );
            assert_eq!(e.pack().quad_count(), 10);
        }
    }
}
