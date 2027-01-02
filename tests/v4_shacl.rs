//! Fixed SHACL regression oracles independent from the deleted SQLite engine.
//! They exercise Full-era semantics through the only supported Pack v4 path.
use ontokiln::engine::OntologyEngine;
use ontokiln::engine::controlled::{self, Options, Status};
use ontokiln::rdf_graph::Graph;
use ontokiln_compiler::v4::Source;
use serde_json::Value;
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;
use tempfile::tempdir;

fn source(root: &Path, name: &str, format: &str, rdf: &str) -> Source {
    let path = root.join(name);
    fs::write(&path, rdf).unwrap();
    Source {
        path,
        document_id: name.to_owned(),
        format: format.to_owned(),
        expected_sha256: format!("{:x}", Sha256::digest(rdf.as_bytes())),
        base_iri: None,
    }
}

fn build(root: &Path, data: &str, format: &str, profile: &str) -> OntologyEngine {
    OntologyEngine::build(&[source(root, "data.rdf", format, data)], profile, &[])
        .unwrap()
        .0
}

fn validate(root: &Path, engine: &OntologyEngine, shapes: &str) -> Value {
    let external = source(root, "shapes.ttl", "turtle", shapes);
    engine
        .validate_shape_sources(&[external], None, None, 64)
        .unwrap()
}

#[test]
fn shacl_sparql_constraint_and_sequence_path_consume_closure() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:a> <urn:edge> <urn:b> .\n<urn:b> <urn:name> \"Bob\"; <urn:blocked> true .",
        "turtle",
        "no-rules-v1",
    );
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:Shape> a sh:NodeShape; sh:targetNode <urn:a>;
          sh:property [ sh:path (<urn:edge> <urn:name>); sh:hasValue "Bob" ];
          sh:sparql [
            sh:select "SELECT $this WHERE { $this <urn:edge> ?b . ?b <urn:blocked> true }"
          ] .
    "#;
    let report = validate(root.path(), &engine, shapes);
    assert_eq!(report["conforms"], false);
    assert_eq!(report["checked_shapes"], 1);
    let violations = report["report"]["violations"].as_array().unwrap();
    assert_eq!(violations.len(), 1);
    assert!(
        violations[0]["source_constraint_component"]
            .as_str()
            .unwrap()
            .ends_with("SPARQLConstraintComponent")
    );
}

#[test]
fn prepared_paths_are_scoped_to_shape_and_validation() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"
        <urn:a> <urn:edge> <urn:node>; <urn:direct> "good" .
        <urn:b> <urn:edge> <urn:missing>; <urn:direct> "bad" .
        <urn:node> <urn:label> "good" .
        "#,
        "turtle",
        "no-rules-v1",
    );
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:A> a sh:PropertyShape; sh:targetNode <urn:a>, <urn:b>;
            sh:path (<urn:edge> <urn:label>); sh:hasValue "good" .
        <urn:B> a sh:PropertyShape; sh:targetNode <urn:a>, <urn:b>;
            sh:path <urn:direct>; sh:hasValue "bad" .
    "#;
    let check = |shapes: &str, expected: &[(&str, &str, &str)]| {
        let report = validate(root.path(), &engine, shapes);
        let rows = report["report"]["violations"].as_array().unwrap();
        let mut actual: Vec<_> = rows
            .iter()
            .map(|row| {
                (
                    row["source_shape"].as_str().unwrap(),
                    row["focus_node"].as_str().unwrap(),
                    row["path"].as_str().unwrap(),
                )
            })
            .collect();
        actual.sort_unstable();
        assert_eq!(actual, expected);
    };
    let original = [
        ("urn:A", "urn:b", "(<urn:edge>/<urn:label>)"),
        ("urn:B", "urn:a", "<urn:direct>"),
    ];
    check(shapes, &original);
    check(
        &shapes.replace("<urn:direct>", "<urn:absent>"),
        &[
            original[0],
            ("urn:B", "urn:a", "<urn:absent>"),
            ("urn:B", "urn:b", "<urn:absent>"),
        ],
    );
    check(shapes, &original);
}

#[test]
fn shacl_sparql_uses_deduplicated_closure_without_named_graphs() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"
        @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
        <urn:Child> rdfs:subClassOf <urn:Parent> .
        <urn:s> a <urn:Child> .
        <urn:g1> { <urn:s> <urn:p> _:b . }
        <urn:g2> { <urn:s> <urn:p> _:b . }
        "#,
        "trig",
        "rdfs-supported-v1",
    );
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:Shape> a sh:NodeShape ; sh:targetNode <urn:s> ;
          sh:sparql [
            sh:message "one blank value and an inferred type" ;
            sh:select """SELECT $this WHERE {
              { SELECT (COUNT(*) AS ?n) WHERE { <urn:s> <urn:p> ?o . FILTER(isBlank(?o)) } }
              $this a <urn:Parent> .
              FILTER(?n = 1 && $this = <urn:s>)
            }"""
          ], [
            sh:message "unexpected unbound named graph" ;
            sh:select "SELECT $this WHERE { GRAPH ?graph { $this <urn:p> ?o } }"
          ], [
            sh:message "unexpected fixed named graph" ;
            sh:select "SELECT $this WHERE { GRAPH <urn:g1> { $this <urn:p> ?o } }"
          ] .
    "#;
    let expected = validate(root.path(), &engine, shapes);
    assert_eq!(expected["report"]["target_count"], 1);
    assert_eq!(expected["conforms"], false, "{expected}");
    assert_eq!(expected["violations"], 1, "{expected}");
    assert_eq!(
        expected["report"]["violations"][0]["message"],
        "one blank value and an inferred type"
    );
    let path = root.path().join("closure.pack");
    engine.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    std::thread::scope(|scope| {
        let query = scope.spawn(|| {
            loaded
                .query(
                    "SELECT ?g WHERE { GRAPH ?g { <urn:s> <urn:p> ?o } } ORDER BY ?g",
                    ontokiln_pack::v4::View::Closure,
                )
                .unwrap()
        });
        assert_eq!(validate(root.path(), &loaded, shapes), expected);
        let solutions: Value = serde_json::from_slice(&query.join().unwrap()).unwrap();
        assert_eq!(
            solutions["results"]["bindings"],
            serde_json::json!([{"g":{"type":"uri","value":"urn:g1"}},
                               {"g":{"type":"uri","value":"urn:g2"}}])
        );
    });
}

#[test]
fn controlled_validation_discards_stops_and_preserves_completed_violations() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:s> <urn:p> <urn:o> .",
        "turtle",
        "no-rules-v1",
    );
    // A failed inner scan must not turn NOT EXISTS into a valid result.
    let mut shapes = Graph::default();
    for (subject, local, object) in [
        ("<urn:Shape>", "targetNode", "<urn:s>"),
        ("<urn:Shape>", "sparql", "<urn:Check>"),
        (
            "<urn:Check>",
            "select",
            "\"SELECT $this WHERE { FILTER NOT EXISTS { $this <urn:p> <urn:o> } }\"",
        ),
        ("<urn:Shape>", "property", "<urn:Property>"),
        ("<urn:Property>", "path", "<urn:p>"),
        ("<urn:Property>", "hasValue", "<urn:missing>"),
    ] {
        shapes.triples.insert([
            subject.into(),
            format!("<http://www.w3.org/ns/shacl#{local}>"),
            object.into(),
        ]);
    }
    let run =
        |options: &Options| controlled::validate(&engine, Some(&shapes), None, None, 64, options);
    let expected = engine.validate(Some(&shapes), None, None, 64).unwrap();
    assert_eq!(expected["violations"], 1);
    let reply = run(&Options {
        max_scan_rows: Some(1),
        ..Options::default()
    });
    assert_eq!(reply.report.status, Status::Complete, "{:?}", reply.report);
    assert_eq!(reply.report.scan_rows, 1);
    assert_eq!(
        serde_json::from_slice::<Value>(&reply.answer.unwrap()).unwrap(),
        expected
    );
    let reply = run(&Options {
        max_scan_rows: Some(0),
        allow_truncation: true,
        ..Options::default()
    });
    assert_eq!(reply.report.status, Status::ScanBudgetExceeded);
    assert!(reply.answer.is_none());

    let cancelled = Options::default();
    cancelled.cancellation.cancel();
    assert_eq!(run(&cancelled).report.status, Status::Cancelled);
    std::thread::scope(|s| {
        s.spawn(|| assert_eq!(run(&Options::default()).report.status, Status::Complete));
        let timed_out = run(&Options {
            timeout: Some(std::time::Duration::ZERO),
            ..Options::default()
        });
        assert_eq!(timed_out.report.status, Status::TimedOut);
        assert!(timed_out.answer.is_none());
    });
}

#[test]
fn controlled_report_bytes_are_exact_and_never_publish_a_prefix() {
    let root = tempdir().unwrap();
    let engine = build(root.path(), "", "turtle", "no-rules-v1");
    let subject = "<urn:Shape>";
    let mut shapes = Graph::default();
    shapes.triples.extend([
        [
            subject.into(),
            "<http://www.w3.org/ns/shacl#targetNode>".into(),
            "<urn:s>".into(),
        ],
        [
            subject.into(),
            "<http://www.w3.org/ns/shacl#sparql>".into(),
            "<urn:Constraint>".into(),
        ],
        [
            "<urn:Constraint>".into(),
            "<http://www.w3.org/ns/shacl#select>".into(),
            oxrdf::Literal::new_simple_literal("SELECT $this WHERE { FILTER($this = <urn:s>) }")
                .to_string(),
        ],
        [
            "<urn:Constraint>".into(),
            "<http://www.w3.org/ns/shacl#message>".into(),
            oxrdf::Literal::new_simple_literal("字\"\n".repeat(2_000)).to_string(),
        ],
    ]);
    shapes.triples.extend([
        [
            subject.into(),
            "<http://www.w3.org/ns/shacl#sparql>".into(),
            "<urn:Small>".into(),
        ],
        [
            "<urn:Small>".into(),
            "<http://www.w3.org/ns/shacl#select>".into(),
            oxrdf::Literal::new_simple_literal("SELECT $this WHERE { VALUES ?row { 1 1 } }")
                .to_string(),
        ],
        [
            "<urn:Small>".into(),
            "<http://www.w3.org/ns/shacl#message>".into(),
            oxrdf::Literal::new_simple_literal("small 字\"").to_string(),
        ],
    ]);
    let expected = engine.validate(Some(&shapes), None, None, 64).unwrap();
    assert_eq!(expected["violations"], 2);
    let expected = serde_json::to_vec(&expected).unwrap();
    assert!(expected.len() > 4096);
    for (cap, status) in [
        (expected.len(), Status::Complete),
        (expected.len() - 1, Status::OutputBudgetExceeded),
        (0, Status::OutputBudgetExceeded),
    ] {
        let reply = controlled::validate(
            &engine,
            Some(&shapes),
            None,
            None,
            64,
            &Options {
                max_output_bytes: Some(cap),
                allow_truncation: true,
                ..Options::default()
            },
        );
        assert_eq!(reply.report.status, status, "{:?}", reply.report);
        assert_eq!(
            reply.answer.as_deref(),
            (status == Status::Complete).then_some(expected.as_slice())
        );
    }
}

#[test]
fn shacl_target_class_uses_materialized_rdfs_subclasses() {
    let root = tempdir().unwrap();
    let data = r#"
        @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
        <urn:Dog> rdfs:subClassOf <urn:Animal> .
        <urn:Fido> a <urn:Dog> .
    "#;
    let engine = build(root.path(), data, "turtle", "rdfs-supported-v1");
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:Shape> a sh:NodeShape; sh:targetClass <urn:Animal>;
          sh:property [ sh:path <urn:name>; sh:minCount 1 ] .
    "#;
    let report = validate(root.path(), &engine, shapes);
    assert_eq!(report["conforms"], false);
    assert_eq!(report["checked_shapes"], 1);
    assert!(report["violations"].as_u64().unwrap() > 0);
    let covered = report["report"]["coverage"].as_array().unwrap();
    assert!(
        covered[0]["focus_nodes"]
            .as_array()
            .unwrap()
            .iter()
            .any(|node| node == "urn:Fido" || node == "<urn:Fido>")
    );
}

#[test]
fn shacl_data_graph_includes_named_graph_facts() {
    let root = tempdir().unwrap();
    let data = "<urn:g> { <urn:item> <urn:required> <urn:value> . }";
    let engine = build(root.path(), data, "trig", "no-rules-v1");
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:Shape> a sh:NodeShape; sh:targetNode <urn:item>;
          sh:property [ sh:path <urn:required>; sh:minCount 1 ] .
    "#;
    let report = validate(root.path(), &engine, shapes);
    assert_eq!(report["checked_shapes"], 1);
    assert_eq!(report["conforms"], true);
    assert_eq!(report["violations"], 0);
}

#[test]
fn native_shapes_read_distinct_pack_closure_before_and_after_reload() {
    let root = tempdir().unwrap();
    let data = r#"
        @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
        @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
        <urn:item> <urn:age> "007"^^xsd:integer .
        <urn:age> rdfs:subPropertyOf <urn:value> .
        <urn:a> { <urn:item> <urn:label> "nom"@fr ; <urn:details> _:record . }
        <urn:b> { <urn:item> <urn:label> "nom"@fr . }
    "#;
    let engine = build(root.path(), data, "trig", "rdfs-supported-v1");
    let path = root.path().join("native.pack");
    engine.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    // The typed value only occurs by inference, the language-tagged string
    // twice across named graphs, and the blank node only in one named graph.
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
        @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
        <urn:Shape> a sh:NodeShape ; sh:targetNode <urn:item> ;
            sh:property <urn:Number>, <urn:Label>, <urn:Details> .
        <urn:Number> sh:path <urn:value> ; sh:minCount 1 ; sh:datatype xsd:integer .
        <urn:Label> sh:path <urn:label> ; sh:minCount 1 ; sh:maxCount 1 ; sh:datatype rdf:langString .
        <urn:Details> sh:path <urn:details> ; sh:minCount 1 ; sh:nodeKind sh:BlankNode .
    "#;
    let wrong = shapes.replace("sh:maxCount 1", "sh:maxCount 0");
    let mut reports = Vec::new();
    for instance in [&engine, &loaded] {
        // Exercise the complete native union even if the property checks
        // below would have qualified for the direct-value projection.
        let seed = r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:Warm> a sh:NodeShape; sh:targetNode <urn:item>; sh:class <urn:MissingSeedType> ."#;
        assert_eq!(validate(root.path(), instance, seed)["conforms"], false);
        let accepted = validate(root.path(), instance, shapes);
        assert_eq!(accepted["conforms"], true, "{accepted}");
        assert_eq!(accepted["report"]["target_count"], 1);
        let rejected = validate(root.path(), instance, &wrong);
        assert_eq!(rejected["violations"], 1, "{rejected}");
        assert_eq!(validate(root.path(), instance, shapes), accepted);
        reports.push((accepted, rejected));
    }
    assert_eq!(reports[0], reports[1]);
}

#[test]
fn embedded_admission_checks_predicates_in_the_full_pack_closure() {
    let root = tempdir().unwrap();
    let data = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix owl: <http://www.w3.org/2002/07/owl#> .
        @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
        <urn:Shape> a sh:NodeShape ; sh:targetNode <urn:item> .
        <urn:p> rdfs:subPropertyOf sh:unlisted .
        <urn:item> <urn:mentions> sh:unlisted, owl:imports, <http://www.w3.org/ns/shacl0#rule> .
        sh:unlisted <urn:mentions> <urn:item> .
    "#;
    let engine = build(root.path(), data, "trig", "rdfs-supported-v1");
    let report = engine.validate(None, None, None, 64).unwrap();
    assert_eq!(report["conforms"], true, "{report}");
    assert_eq!(report["checked_shapes"], 1);

    for (index, (extra, expected)) in [
        (
            "<urn:unselected> <urn:p> <urn:item> .",
            "unsupported Shapes predicate: <http://www.w3.org/ns/shacl#unlisted>",
        ),
        (
            "<urn:g> { <urn:unselected> sh:unlisted <urn:item> . }",
            "unsupported Shapes predicate: <http://www.w3.org/ns/shacl#unlisted>",
        ),
        (
            "<urn:g> { <urn:aaa> owl:imports <urn:item> . } <urn:zzz> sh:unlisted <urn:item> .",
            "remote Shapes imports are unsupported",
        ),
        (
            "<urn:aaa> sh:unlisted <urn:item> . <urn:g> { <urn:zzz> owl:imports <urn:item> . }",
            "unsupported Shapes predicate: <http://www.w3.org/ns/shacl#unlisted>",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let engine = build(
            root.path(),
            &format!("{data}\n{extra}"),
            "trig",
            "rdfs-supported-v1",
        );
        let path = root.path().join(format!("admission-{index}.pack"));
        engine.save_pack(&path).unwrap();
        let loaded = OntologyEngine::load_pack(&path).unwrap();
        for instance in [&engine, &loaded] {
            for _ in 0..2 {
                let error = instance.validate(None, None, None, 64).unwrap_err();
                assert_eq!(error.to_string(), expected, "{extra}");
            }
        }
    }
}

#[test]
fn embedded_admission_checks_terms_beyond_the_index_probe_limit() {
    use std::fmt::Write;

    let root = tempdir().unwrap();
    let mut data = String::from("@prefix sh: <http://www.w3.org/ns/shacl#> .\n");
    for index in 0..129 {
        writeln!(data, "<urn:item> <urn:mentions> sh:a{index:03} .").unwrap();
    }
    let engine = build(root.path(), &data, "turtle", "no-rules-v1");
    assert_eq!(
        engine.validate(None, None, None, 64).unwrap()["conforms"],
        true
    );

    data.push_str("<urn:item> sh:zzz <urn:item> .");
    let engine = build(root.path(), &data, "turtle", "no-rules-v1");
    let error = engine.validate(None, None, None, 64).unwrap_err();
    assert_eq!(
        error.to_string(),
        "unsupported Shapes predicate: <http://www.w3.org/ns/shacl#zzz>"
    );
}

#[test]
fn reachable_schema_projection_keeps_the_first_constraint_in_both_walks() {
    use std::fmt::Write;

    let root = tempdir().unwrap();
    let mut data = String::from(
        r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:Shape> sh:targetNode <urn:focus>; sh:property <urn:Property> .
        <urn:Property> sh:minCount 2; sh:path <urn:p> .
        <urn:focus> <urn:p> <urn:value> .
        "#,
    );
    for unrelated in [0, 128] {
        for index in 0..unrelated {
            writeln!(data, "<urn:unrelated:{index:03}> <urn:p> <urn:value> .").unwrap();
        }
        let engine = build(root.path(), &data, "turtle", "no-rules-v1");
        let report = engine.validate(None, None, None, 64).unwrap();
        let external = source(root.path(), "same-shapes.ttl", "turtle", &data);
        let external = engine
            .validate_shape_sources(&[external], None, None, 64)
            .unwrap();
        assert_eq!(report, external);
        assert_eq!(report["checked_shapes"], 1, "{report}");
        assert_eq!(report["report"]["target_count"], 1, "{report}");
        let violations = report["report"]["violations"].as_array().unwrap();
        assert_eq!(violations.len(), 1, "{report}");
        assert_eq!(violations[0]["focus_node"], "urn:focus");
        assert_eq!(
            violations[0]["source_constraint_component"],
            "http://www.w3.org/ns/shacl#MinCountConstraintComponent"
        );
    }
}

#[test]
fn embedded_shape_lookup_uses_inferred_and_named_constraints() {
    let root = tempdir().unwrap();
    let data = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
        <urn:minimum> rdfs:subPropertyOf sh:minCount .
        <urn:Property> <urn:minimum> 2 .
        <urn:focus> <urn:p> <urn:value> .
        <urn:shape-graph> {
            <urn:Shape> sh:targetNode <urn:focus>; sh:property <urn:Property> .
            <urn:Property> sh:path <urn:p> .
        }
        <urn:duplicate> { <urn:Property> sh:path <urn:p> . }
    "#;
    let engine = build(root.path(), data, "trig", "rdfs-supported-v1");
    let path = root.path().join("embedded.pack");
    engine.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    for instance in [&engine, &loaded] {
        let report = instance.validate(None, None, None, 64).unwrap();
        assert_eq!(report["checked_shapes"], 1, "{report}");
        assert_eq!(report["violations"], 1, "{report}");
        let row = &report["report"]["violations"][0];
        assert_eq!(row["focus_node"], "urn:focus");
        assert_eq!(
            row["source_constraint_component"],
            "http://www.w3.org/ns/shacl#MinCountConstraintComponent"
        );
        let reply = controlled::validate(instance, None, None, None, 64, &Options::default());
        assert_eq!(reply.report.status, Status::Complete);
        assert_eq!(
            serde_json::from_slice::<Value>(&reply.answer.unwrap()).unwrap(),
            report
        );
    }
}

#[test]
fn alternative_inverse_and_repeated_paths_use_the_same_focus() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:a> <urn:p> <urn:b> . <urn:b> <urn:p> <urn:c> . <urn:c> <urn:q> <urn:a> .",
        "turtle",
        "no-rules-v1",
    );
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:Shape> a sh:NodeShape; sh:targetNode <urn:a>;
          sh:property [ sh:path [ sh:alternativePath ( <urn:missing> [ sh:inversePath <urn:q> ] ) ];
                        sh:hasValue <urn:c> ];
          sh:property [ sh:path [ sh:zeroOrMorePath <urn:p> ]; sh:hasValue <urn:a> ];
          sh:property [ sh:path [ sh:oneOrMorePath <urn:p> ]; sh:hasValue <urn:c> ];
          sh:property [ sh:path [ sh:zeroOrOnePath <urn:p> ]; sh:hasValue <urn:b> ] .
    "#;
    let result = validate(root.path(), &engine, shapes);
    assert_eq!(result["conforms"], true, "{result}");
    let changed = shapes.replace("sh:zeroOrMorePath", "sh:oneOrMorePath");
    assert_eq!(validate(root.path(), &engine, &changed)["conforms"], false);
}

#[test]
fn logical_shapes_distinguish_one_hit_from_two_and_require_every_conjunct() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:a> <urn:p> <urn:b> .",
        "turtle",
        "no-rules-v1",
    );
    for (kind, second, expected) in [
        ("xone", "a", false),
        ("xone", "b", true),
        ("or", "b", true),
        ("and", "b", false),
        ("and", "a", true),
    ] {
        let shapes = format!(
            r#"
            @prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:Shape> a sh:NodeShape; sh:targetNode <urn:a>;
               sh:{kind} ( [ sh:hasValue <urn:a> ] [ sh:hasValue <urn:{second}> ] ) .
        "#
        );
        let result = validate(root.path(), &engine, &shapes);
        assert_eq!(result["conforms"], expected, "{kind} {second} {result}");
    }
}

#[test]
fn custom_validators_bind_the_current_shape_focus_parameter_and_each_value() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:a> <urn:p> <urn:good>, <urn:bad> .",
        "turtle",
        "no-rules-v1",
    );
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix ex: <https://example.org/> .
        ex:Shape a sh:PropertyShape; sh:targetNode <urn:a>;
          sh:path <urn:p>; ex:allowed <urn:good> .
        ex:Check a sh:ConstraintComponent;
          sh:parameter [ sh:path ex:allowed ];
          sh:validator [ sh:ask "ASK { FILTER ($this = <urn:a> && $currentShape = <https://example.org/Shape> && $value = $allowed) }" ] .
    "#;
    let select = shapes.replace(
        "sh:ask \"ASK { FILTER ($this = <urn:a> && $currentShape = <https://example.org/Shape> && $value = $allowed)",
        "sh:select \"SELECT $this WHERE { FILTER ($this = <urn:a> && $currentShape = <https://example.org/Shape> && $value != $allowed)",
    );
    assert_ne!(select, shapes);
    for declaration in [shapes, &select] {
        let report = validate(root.path(), &engine, declaration);
        let rows = report["report"]["violations"].as_array().unwrap();
        assert_eq!(rows.len(), 1, "{report}");
        assert_eq!(
            rows[0]["source_constraint_component"],
            "https://example.org/Check"
        );
        assert_eq!(rows[0]["value"], "urn:bad");
        assert_eq!(rows[0]["focus_node"], "urn:a");
    }
    let malformed = shapes.replace("sh:ask", "sh:select");
    let external = source(root.path(), "invalid.ttl", "turtle", &malformed);
    let err = engine
        .validate_shape_sources(&[external], None, None, 64)
        .unwrap_err();
    assert!(err.to_string().contains("requires SELECT"), "{err}");
}

#[test]
fn inactive_custom_constraints_are_scoped_to_the_shape() {
    let root = tempdir().unwrap();
    let engine = build(root.path(), "", "turtle", "no-rules-v1");
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix ex: <https://example.org/> .
        ex:Inactive a sh:NodeShape; sh:targetNode ex:A, ex:B .
        ex:UsesValidator a sh:NodeShape; sh:targetNode ex:A, ex:B; ex:allowed ex:A .
        ex:Check a sh:ConstraintComponent; sh:parameter [ sh:path ex:allowed ];
          sh:validator [ sh:ask "ASK { FILTER ($this = $allowed && $value = $this) }" ] .
    "#;
    let report = validate(root.path(), &engine, shapes);
    let rows = report["report"]["violations"].as_array().unwrap();
    assert_eq!(rows.len(), 1, "{report}");
    assert_eq!(rows[0]["source_shape"], "https://example.org/UsesValidator");
    assert_eq!(rows[0]["focus_node"], "https://example.org/B");

    let malformed = shapes.replace("sh:parameter [ sh:path ex:allowed ];", "");
    let external = source(root.path(), "invalid.ttl", "turtle", &malformed);
    let error = engine
        .validate_shape_sources(&[external], None, None, 64)
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("declaration requires parameters"),
        "{error}"
    );
}

#[test]
fn custom_constraint_visits_the_last_pair_of_rdf_parameters() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:a> <urn:p> <urn:b> .",
        "turtle",
        "no-rules-v1",
    );
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix ex: <https://example.org/> .
        ex:Shape a sh:NodeShape; sh:targetNode <urn:a>;
          ex:left 1, 2; ex:right 3, 4 .
        ex:Check a sh:ConstraintComponent;
          sh:parameter [ sh:path ex:left ], [ sh:path ex:right ];
          sh:validator [ sh:ask "ASK { FILTER (!($left = 2 && $right = 4)) }" ] .
    "#;
    let result = validate(root.path(), &engine, shapes);
    assert_eq!(result["report"]["violations"][0]["value"], "urn:a");
    let valid = shapes.replace("ex:right 3, 4", "ex:right 3");
    assert_eq!(validate(root.path(), &engine, &valid)["conforms"], true);
}

#[test]
fn target_declarations_without_explicit_shape_types_are_enforced() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:a> <urn:p> <urn:b> .",
        "turtle",
        "no-rules-v1",
    );
    let shapes = r#"
      @prefix sh: <http://www.w3.org/ns/shacl#> .
      <urn:node> sh:targetNode <urn:a>; sh:hasValue <urn:missing> .
      <urn:prop> sh:targetSubjectsOf <urn:p>; sh:path <urn:p>; sh:hasValue <urn:missing> .
    "#;
    let report = validate(root.path(), &engine, shapes);
    assert_eq!(report["conforms"], false, "{report}");
    assert_eq!(report["checked_shapes"], 2);
    assert_eq!(report["violations"], 2);
}

#[test]
fn embedded_targets_deduplicate_shapes_and_respect_explicit_selection() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"
      @prefix sh: <http://www.w3.org/ns/shacl#> .
      <urn:a> a <urn:C>; <urn:p> <urn:b> .
      <urn:typed> a sh:NodeShape; sh:targetClass <urn:C>; sh:targetNode <urn:a>;
          sh:hasValue <urn:a> .
      <urn:implicit> sh:targetObjectsOf <urn:p>; sh:hasValue <urn:a> .
    "#,
        "turtle",
        "no-rules-v1",
    );
    let all = engine.validate(None, None, None, 64).unwrap();
    assert_eq!(all["checked_shapes"], 2, "{all}");
    assert_eq!(all["report"]["target_count"], 2);
    assert_eq!(all["violations"], 1);
    let selected = std::collections::BTreeSet::from(["<urn:implicit>".to_owned()]);
    let one = engine.validate(None, Some(&selected), None, 64).unwrap();
    assert_eq!(one["checked_shapes"], 1);
    assert_eq!(one["violations"], 1);
    let focused = engine
        .validate(None, Some(&selected), Some("<urn:a>"), 64)
        .unwrap();
    assert_eq!(focused["conforms"], true);
}

#[test]
fn external_shapes_scope_blank_nodes_inside_triple_terms_per_document() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:a> <urn:p> <urn:b> .",
        "turtle",
        "no-rules-v1",
    );
    let shape = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:s> a sh:NodeShape; sh:targetNode <<( _:x <urn:p> _:x )>> .
    "#;
    let shapes = ["one.ttl", "two.ttl"].map(|name| source(root.path(), name, "turtle", shape));
    let report = engine
        .validate_shape_sources(&shapes, None, None, 64)
        .unwrap();
    assert_eq!(report["report"]["target_count"], 2, "{report}");
    // Either position alone can distinguish the two documents. Within one
    // document, the two occurrences of _:x must still name the same node.
    let nodes = report["report"]["coverage"][0]["focus_nodes"]
        .as_array()
        .unwrap();
    assert_eq!(nodes.len(), 2);
    for node in nodes {
        let oxrdf::Term::Triple(triple) = node.as_str().unwrap().parse().unwrap() else {
            panic!("expected a triple term, got {node}");
        };
        let oxrdf::NamedOrBlankNode::BlankNode(subject) = triple.subject else {
            panic!("expected a blank subject, got {node}");
        };
        assert_eq!(triple.object, oxrdf::Term::BlankNode(subject));
    }
}

#[test]
fn compact_ask_preserves_prebindings_and_cached_focus_changes() {
    use ontokiln::rdf_graph::Graph;
    use std::collections::BTreeMap;
    let graph = Graph::default();
    let prepared = graph.prepare_queries().unwrap();
    for query in [
        "ASK { FILTER(1 < 2 && $this = <urn:a>) }",
        "ASK { FILTER(1<2&&$this=<urn:a>) }",
        "ASK { # ignored\r FILTER($this=<urn:a>) }",
        r"PREFIX ex: <urn:> ASK { VALUES ?v { ex:x\#y } FILTER($this=<urn:a>) }",
    ] {
        for (focus, expected) in [("<urn:a>", true), ("<urn:b>", false), ("<urn:a>", true)] {
            let bindings = BTreeMap::from([("this".into(), focus.into())]);
            assert_eq!(
                prepared.query_bindings(query, &bindings).unwrap().0,
                Some(expected),
                "{query:?} {focus}"
            );
        }
    }
    for (x, expected) in [(1, true), (0, false)] {
        let bindings = BTreeMap::from([(
            "x".into(),
            format!("\"{x}\"^^<http://www.w3.org/2001/XMLSchema#integer>"),
        )]);
        let query = "ASK { FILTER(1<2&&$x>0) }";
        assert_eq!(
            prepared.query_bindings(query, &bindings).unwrap().0,
            Some(expected)
        );
    }
}

#[test]
fn compact_property_path_never_becomes_a_wildcard() {
    let root = tempdir().unwrap();
    for (predicate, conforms) in [("other", true), ("p", false)] {
        let engine = build(
            root.path(),
            &format!("<urn:a> <urn:p> <urn:good> ; <urn:{predicate}> <urn:bad> ."),
            "turtle",
            "no-rules-v1",
        );
        for query in [
            "SELECT $this WHERE { FILTER(1 < 2 && EXISTS { $this $PATH <urn:bad> }) }",
            "SELECT $this WHERE { FILTER(1<2&&EXISTS{$this$PATH<urn:bad>}) }",
            r"SELECT $this WHERE { # ignored\r $this $PATH <urn:bad> }",
        ] {
            let shapes = format!(
                r#"
                @prefix sh: <http://www.w3.org/ns/shacl#> .
                <urn:Shape> a sh:PropertyShape; sh:targetNode <urn:a>;
                  sh:path <urn:p>; sh:sparql [ sh:select "{query}" ] .
            "#
            );
            let report = validate(root.path(), &engine, &shapes);
            assert_eq!(report["conforms"], conforms, "{query:?} {report}");
        }
    }
}

#[test]
fn path_substitution_preserves_data_and_escaped_local_names() {
    use ontokiln::query::{contains_variable, shacl_path};
    let prefix = r#"PREFIX ex: <urn:> SELECT $this WHERE {
        VALUES ?v { ex:x\#y ex:x\$PATH ex:x\?PATH ex:x\'y <urn:$PATH> "$PATH" '''?PATH''' }
        # $PATH
        $this "#;
    let suffix = " ?o . FILTER(BOUND(?PATHsuffix)) }";
    for variable in ["$PATH", "?PATH"] {
        let input = format!("{prefix}{variable}{suffix}");
        assert_eq!(
            shacl_path(&input, Some("<urn:p>")).unwrap(),
            format!("{prefix}<urn:p>{suffix}")
        );
        assert!(shacl_path(&input, None).is_err());
    }
    let repeated = format!("{prefix}$PATH ?o . $this ?PATH{suffix}");
    assert_eq!(
        shacl_path(&repeated, Some("<urn:p>")).unwrap(),
        format!("{prefix}<urn:p> ?o . $this <urn:p>{suffix}")
    );
    let query = format!("{prefix}<urn:p>{suffix}");
    assert_eq!(shacl_path(&query, None).unwrap(), query);
    assert!(!contains_variable(&query, "PATH"));
    assert!(contains_variable(&query, "PATHsuffix"));
    assert!(contains_variable("ASK { FILTER(1<2&&$x>0) }", "x"));
}

#[test]
fn direct_select_preserves_each_solution_before_deduplication() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"
        <urn:a> <urn:p> <urn:one>, <urn:two> ; <urn:q> <urn:one> .
        <urn:b> <urn:p> <urn:ignored> .
    "#,
        "turtle",
        "no-rules-v1",
    );
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:Shape> a sh:NodeShape; sh:targetNode <urn:a>; sh:sparql <urn:Check> .
        <urn:Check> sh:message "fallback";
          sh:select "SELECT $this ?path ?value ?message WHERE { $this ?path ?value . VALUES ?copy { 1 2 } BIND(STR(?value) AS ?message) }" .
    "#;
    let report = validate(root.path(), &engine, shapes);
    assert_eq!(report["violations"], 3, "{report}");
    assert_eq!(
        report["report"]["coverage"],
        serde_json::json!([{"shape":"urn:Shape", "target_count":1, "focus_nodes":["<urn:a>"]}])
    );
    let rows = report["report"]["violations"].as_array().unwrap();
    let mut actual = Vec::new();
    for row in rows {
        assert_eq!(row["focus_node"], "urn:a");
        assert_eq!(row["source_constraint"], "urn:Check");
        assert_eq!(row["message"], row["value"]);
        actual.push((
            row["path"].as_str().unwrap(),
            row["value"].as_str().unwrap(),
        ));
    }
    assert_eq!(
        actual,
        [
            ("<urn:p>", "urn:one"),
            ("<urn:q>", "urn:one"),
            ("<urn:p>", "urn:two")
        ]
    );
}

#[test]
fn direct_select_binds_the_current_shape_on_each_evaluation() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:a> <urn:p> <urn:b> .",
        "turtle",
        "no-rules-v1",
    );
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:A> a sh:NodeShape; sh:targetNode <urn:a>; sh:sparql <urn:C> .
        <urn:B> a sh:NodeShape; sh:targetNode <urn:a>; sh:sparql <urn:C> .
        <urn:C> sh:message "constraint message";
          sh:select "SELECT $this WHERE { FILTER($currentShape = <urn:B> && $this = <urn:a>) }" .
    "#;
    let report = validate(root.path(), &engine, shapes);
    assert_eq!(report["violations"], 1, "{report}");
    let row = &report["report"]["violations"][0];
    assert_eq!(row["source_shape"], "urn:B");
    assert_eq!(row["message"], "constraint message");
    assert_eq!(row["source_constraint"], "urn:C");
}

#[test]
fn direct_select_failure_is_not_an_ordinary_violation() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:a> <urn:p> 1, 2 .",
        "turtle",
        "no-rules-v1",
    );
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:Shape> a sh:NodeShape; sh:targetNode <urn:a>; sh:sparql [
          sh:select "SELECT $this ?value (?value = 2 AS ?failure) WHERE { $this <urn:p> ?value } ORDER BY ?value"
        ] .
    "#;
    let input = source(root.path(), "failure.ttl", "turtle", shapes);
    let error = engine
        .validate_shape_sources(&[input], None, None, 64)
        .unwrap_err();
    assert!(error.to_string().contains("failure"), "{error}");
    assert_eq!(
        validate(root.path(), &engine, &shapes.replace("= 2", "= 3"))["violations"],
        2
    );
}

#[test]
fn direct_select_keeps_term_identity_and_constraint_identity_after_reload() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"<urn:a> <urn:p> <urn:x>, "urn:x" ."#,
        "turtle",
        "no-rules-v1",
    );
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:Shape> a sh:PropertyShape; sh:targetNode <urn:a>;
            sh:path <urn:p>; sh:sparql <urn:C1>, <urn:C2> .
        <urn:C1> sh:select "SELECT * WHERE { $this $PATH ?value }" .
        <urn:C2> sh:select "SELECT DISTINCT $this ?value WHERE { $this $PATH ?value } ORDER BY ?value" .
    "#;
    let file = root.path().join("data.pack");
    engine.save_pack(&file).unwrap();
    let restored = OntologyEngine::load_pack(&file).unwrap();
    for reader in [&engine, &restored] {
        let report = validate(root.path(), reader, shapes);
        let mut pairs = Vec::new();
        for row in report["report"]["violations"].as_array().unwrap() {
            assert_eq!(row["path"], "<urn:p>");
            assert_eq!(row["value"], "urn:x");
            pairs.push((
                row["source_constraint"].as_str().unwrap(),
                row["value_term"].as_str().unwrap(),
            ));
        }
        pairs.sort_unstable();
        assert_eq!(
            pairs,
            [
                ("urn:C1", "\"urn:x\""),
                ("urn:C1", "<urn:x>"),
                ("urn:C2", "\"urn:x\""),
                ("urn:C2", "<urn:x>")
            ]
        );
    }
}

#[test]
fn constraints_reject_unavailable_shapes_graph_and_explicit_failure() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:a> <urn:p> <urn:b> .",
        "turtle",
        "no-rules-v1",
    );
    let direct = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:A> a sh:NodeShape; sh:targetNode <urn:a>; sh:sparql [
           sh:select "SELECT $this WHERE { FILTER(BOUND($shapesGraph)) }"
        ] .
    "#;
    let custom = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix ex: <https://example.org/> .
        ex:Shape a sh:NodeShape; sh:targetNode <urn:a>; ex:allowed <urn:a> .
        ex:Check a sh:ConstraintComponent; sh:parameter [ sh:path ex:allowed ];
          sh:validator [ sh:select "SELECT $this (true AS ?failure) WHERE { FILTER($this = $allowed) }" ] .
    "#;
    for (text, message) in [(direct, "shapesGraph"), (custom, "failure")] {
        let input = source(root.path(), "check.ttl", "turtle", text);
        let error = engine
            .validate_shape_sources(&[input], None, None, 64)
            .unwrap_err();
        assert!(error.to_string().contains(message), "{error}");
    }
    let data_only = direct.replace("BOUND($shapesGraph)", "STRLEN('$shapesGraph') > 0");
    assert_eq!(validate(root.path(), &engine, &data_only)["violations"], 1);
}

#[test]
fn disjoint_siblings_exclude_the_current_value_shape_across_properties() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:s> <urn:p> <urn:a> .",
        "turtle",
        "no-rules-v1",
    );
    // Two property shapes of the same parent may reuse a value shape.
    // Only a *different* sibling value shape can disqualify <urn:a>.
    for (sibling, disjoint, conforms) in [
        ("A", true, true),
        ("AlsoA", true, false),
        ("AlsoA", false, true),
        ("B", true, true),
    ] {
        let shapes = format!(
            r#"
            @prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:Parent> a sh:NodeShape; sh:targetNode <urn:s>; sh:property <urn:P>, <urn:Q> .
            <urn:P> sh:path <urn:p>; sh:qualifiedValueShape <urn:A>; sh:qualifiedMinCount 1;
                sh:qualifiedValueShapesDisjoint {disjoint} .
            <urn:Q> sh:path <urn:q>; sh:qualifiedValueShape <urn:{sibling}>; sh:qualifiedMinCount 0 .
            <urn:A> sh:hasValue <urn:a> .
            <urn:AlsoA> sh:hasValue <urn:a> .
            <urn:B> sh:hasValue <urn:b> .
        "#
        );
        let result = validate(root.path(), &engine, &shapes);
        assert_eq!(
            result["conforms"], conforms,
            "{sibling} {disjoint} {result}"
        );
        assert_eq!(result["violations"], u64::from(!conforms));
    }
}

#[test]
fn explicit_focus_can_take_zero_steps_outside_the_graph() {
    let root = tempdir().unwrap();
    for data in ["", "<urn:b> <urn:p> <urn:c> ."] {
        let engine = build(root.path(), data, "turtle", "no-rules-v1");
        for (path, expected) in [
            ("[ sh:zeroOrOnePath <urn:p> ]", true),
            ("[ sh:zeroOrMorePath <urn:p> ]", true),
            ("[ sh:oneOrMorePath <urn:p> ]", false),
            ("[ sh:inversePath [ sh:zeroOrOnePath <urn:p> ] ]", true),
            (
                "( [ sh:zeroOrMorePath <urn:p> ] [ sh:zeroOrOnePath <urn:q> ] )",
                true,
            ),
            ("( [ sh:zeroOrMorePath <urn:p> ] <urn:q> )", false),
            (
                "[ sh:alternativePath ( <urn:q> [ sh:zeroOrOnePath <urn:p> ] ) ]",
                true,
            ),
            ("[ sh:oneOrMorePath [ sh:zeroOrOnePath <urn:p> ] ]", true),
        ] {
            let shapes = format!(
                "@prefix sh: <http://www.w3.org/ns/shacl#> .
                <urn:S> a sh:PropertyShape; sh:targetNode <urn:a>, <urn:z>;
                    sh:path {path}; sh:hasValue <urn:z> ."
            );
            let report = validate(root.path(), &engine, &shapes);
            assert_eq!(
                report["violations"],
                if expected { 1 } else { 2 },
                "{path} {report}"
            );
            if expected {
                assert_eq!(report["report"]["violations"][0]["focus_term"], "<urn:a>");
            }
            let count = shapes.replace("sh:hasValue <urn:z>", "sh:minCount 1");
            let report = validate(root.path(), &engine, &count);
            assert_eq!(report["conforms"], expected, "{path} count {report}");
            assert_eq!(report["violations"], if expected { 0 } else { 2 });
        }
    }
}

#[test]
fn native_inverse_sequences_reverse_every_step() {
    let dir = tempdir().unwrap();
    let engine = build(
        dir.path(),
        "<urn:a> <urn:p> <urn:b>. <urn:b> <urn:q> <urn:c>. <urn:c> <urn:q> <urn:d>.",
        "turtle",
        "no-rules-v1",
    );
    for (path, start, end) in [
        ("[ sh:inversePath ( <urn:p> <urn:q> ) ]", "c", "a"),
        ("[ sh:inversePath [ sh:inversePath <urn:p> ] ]", "a", "b"),
        (
            "[ sh:inversePath [ sh:alternativePath ( <urn:p> <urn:q> ) ] ]",
            "c",
            "b",
        ),
        (
            "[ sh:inversePath ( <urn:p> [ sh:oneOrMorePath <urn:q> ] ) ]",
            "d",
            "a",
        ),
        (
            "[ sh:inversePath ( <urn:p> [ sh:zeroOrMorePath <urn:q> ] ) ]",
            "b",
            "a",
        ),
    ] {
        let shapes = format!(
            "@prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:S> a sh:PropertyShape; sh:targetNode <urn:{start}>;
                sh:path {path}; sh:minCount 1; sh:maxCount 1; sh:in ( <urn:{end}> ) ."
        );
        let report = validate(dir.path(), &engine, &shapes);
        assert_eq!(report["conforms"], true, "{path} {report}");
        let wrong = shapes.replace(&format!("sh:in ( <urn:{end}> )"), "sh:in ( <urn:wrong> )");
        let report = validate(dir.path(), &engine, &wrong);
        assert_eq!(report["conforms"], false, "{path} {report}");
    }
}

#[test]
fn qualified_sibling_failure_survives_an_earlier_match() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:s> <urn:p> <urn:a> .",
        "turtle",
        "no-rules-v1",
    );
    let pack = root.path().join("qualified.pack");
    engine.save_pack(&pack).unwrap();
    let restored = OntologyEngine::load_pack(&pack).unwrap();
    // Only p has a value. The siblings can fail only when visited from P.
    for (first, last) in [("A", "Z"), ("Z", "A")] {
        for (target, disjoint, failure, expected) in [
            ("a", true, true, None),
            ("b", true, true, None),
            ("a", false, true, Some(true)),
            ("a", true, false, Some(false)),
        ] {
            let shapes = format!(
                r#"
                @prefix sh: <http://www.w3.org/ns/shacl#> .
                <urn:Parent> a sh:NodeShape; sh:targetNode <urn:s>; sh:property <urn:P>, <urn:Q>, <urn:R> .
                <urn:P> sh:path <urn:p>; sh:qualifiedValueShape <urn:Child>; sh:qualifiedMinCount 1;
                    sh:qualifiedValueShapesDisjoint {disjoint} .
                <urn:Child> sh:hasValue <urn:{target}> .
                <urn:Q> sh:path <urn:q>; sh:qualifiedValueShape <urn:{first}>; sh:qualifiedMinCount 0 .
                <urn:R> sh:path <urn:r>; sh:qualifiedValueShape <urn:{last}>; sh:qualifiedMinCount 0 .
                <urn:{first}> sh:hasValue <urn:a> .
                <urn:{last}> sh:sparql [ sh:select "SELECT $this ({failure} AS ?failure) WHERE {{ }}" ] .
            "#
            );
            let input = source(root.path(), "siblings.ttl", "turtle", &shapes);
            for e in [&engine, &restored] {
                let result = e.validate_shape_sources(std::slice::from_ref(&input), None, None, 64);
                match expected {
                    None => assert!(result.unwrap_err().to_string().contains("failure=true")),
                    Some(pass) => assert_eq!(result.unwrap()["conforms"], pass),
                }
            }
        }
    }
}

#[test]
fn qualified_sibling_order_selects_the_first_error() {
    let dir = tempdir().unwrap();
    let engine = build(
        dir.path(),
        "<urn:s> <urn:p> <urn:x> .",
        "turtle",
        "no-rules-v1",
    );
    let pack = dir.path().join("order.pack");
    engine.save_pack(&pack).unwrap();
    let restored = OntologyEngine::load_pack(&pack).unwrap();
    // Each sibling fails differently. Only the sibling name controls
    // which error reaches the caller, even if the parents are reordered.
    for (cycle, fail, reason) in [("A", "Z", "recursive SHACL"), ("Z", "A", "failure=true")] {
        for (left, right) in [("Q", "R"), ("R", "Q")] {
            let ttl = format!(
                r#"
                @prefix sh: <http://www.w3.org/ns/shacl#> .
                <urn:P> a sh:PropertyShape; sh:targetNode <urn:s>; sh:path <urn:p>;
                    sh:qualifiedValueShape <urn:Child>; sh:qualifiedMinCount 1;
                    sh:qualifiedValueShapesDisjoint true .
                <urn:Child> sh:nodeKind sh:IRI .
                <urn:Left> sh:property <urn:P>, <urn:{left}> .
                <urn:Right> sh:property <urn:P>, <urn:{right}> .
                <urn:Q> sh:path <urn:q>; sh:qualifiedValueShape <urn:{cycle}>; sh:qualifiedMinCount 0 .
                <urn:R> sh:path <urn:r>; sh:qualifiedValueShape <urn:{fail}>; sh:qualifiedMinCount 0 .
                <urn:{cycle}> sh:node <urn:{cycle}> .
                <urn:{fail}> sh:sparql [ sh:select "SELECT $this (true AS ?failure) WHERE {{ }}" ] .
            "#
            );
            let input = [source(dir.path(), "order.ttl", "turtle", &ttl)];
            for e in [&engine, &restored] {
                let err = e
                    .validate_shape_sources(&input, None, None, 64)
                    .unwrap_err();
                assert!(err.to_string().contains(reason), "{cycle} {left} {err}");
            }
        }
    }
}

#[test]
fn qualified_count_propagates_failure_after_a_valid_value() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:s> <urn:p> <urn:b>, <urn:a> .",
        "turtle",
        "no-rules-v1",
    );
    let pack = root.path().join("count.pack");
    engine.save_pack(&pack).unwrap();
    let restored = OntologyEngine::load_pack(&pack).unwrap();
    // Values are visited in term order. The first counts. At b the A
    // sibling matches, but Z must still be checked for a validation failure.
    for (excluded, failure_at, exact, expected) in [
        ("b", "c", 1, Some(true)),
        ("b", "c", 2, Some(false)),
        ("b", "b", 1, None),
        ("c", "c", 2, Some(true)),
    ] {
        let shapes = format!(
            r#"
            @prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:Parent> a sh:NodeShape; sh:targetNode <urn:s>; sh:property <urn:P>, <urn:Q>, <urn:R> .
            <urn:P> sh:path <urn:p>; sh:qualifiedValueShape <urn:Child>;
                sh:qualifiedMinCount {exact}; sh:qualifiedMaxCount {exact}; sh:qualifiedValueShapesDisjoint true .
            <urn:Child> sh:nodeKind sh:IRI .
            <urn:Q> sh:path <urn:q>; sh:qualifiedValueShape <urn:A>; sh:qualifiedMinCount 0 .
            <urn:R> sh:path <urn:r>; sh:qualifiedValueShape <urn:Z>; sh:qualifiedMinCount 0 .
            <urn:A> sh:hasValue <urn:{excluded}> .
            <urn:Z> sh:sparql [ sh:select "SELECT $this ($this = <urn:{failure_at}> AS ?failure) WHERE {{ }}" ] .
        "#
        );
        let input = source(root.path(), "count.ttl", "turtle", &shapes);
        for e in [&engine, &restored] {
            let result = e.validate_shape_sources(std::slice::from_ref(&input), None, None, 64);
            match expected {
                None => assert!(result.unwrap_err().to_string().contains("failure=true")),
                Some(pass) => assert_eq!(result.unwrap()["conforms"], pass),
            }
        }
    }
}

#[test]
fn qualified_bounds_report_each_property_violation_once() {
    let dir = tempdir().unwrap();
    let engine = build(
        dir.path(),
        r#"<urn:one> <urn:p> <urn:x>, "skip" . <urn:two> <urn:p> <urn:x>, <urn:y> ."#,
        "turtle",
        "no-rules-v1",
    );
    let pack = dir.path().join("bounds.pack");
    engine.save_pack(&pack).unwrap();
    let loaded = OntologyEngine::load_pack(&pack).unwrap();
    // Both roots forward the same property rows. The three distinct
    // focus nodes have zero, one and two qualifying values respectively.
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:A> a sh:NodeShape; sh:targetNode <urn:zero>, <urn:one>, <urn:two>; sh:property <urn:P> .
        <urn:B> a sh:NodeShape; sh:targetNode <urn:zero>, <urn:one>, <urn:two>; sh:property <urn:P> .
        <urn:P> sh:path <urn:p>; sh:message "wrong count"; sh:qualifiedValueShape <urn:Child>;
            sh:qualifiedMinCount 1; sh:qualifiedMaxCount 1 .
        <urn:Child> sh:nodeKind sh:IRI .
    "#;
    let inclusive = shapes
        .replace("qualifiedMinCount 1", "qualifiedMinCount 0")
        .replace("qualifiedMaxCount 1", "qualifiedMaxCount 2");
    for e in [&engine, &loaded] {
        let report = validate(dir.path(), e, shapes);
        assert_eq!(report["checked_shapes"], 2);
        assert_eq!(report["report"]["target_count"], 6);
        assert_eq!(report["conforms"], false);
        assert_eq!(report["violations"], 2);
        let rows = report["report"]["violations"].as_array().unwrap();
        assert_eq!(rows.len(), 2);
        for (focus, bound) in [("zero", "Min"), ("two", "Max")] {
            let expected = serde_json::json!({
                "focus_node": format!("urn:{focus}"),
                "focus_term": format!("<urn:{focus}>"),
                "path": "<urn:p>",
                "message": "wrong count",
                "source_shape": "urn:P",
                "source_constraint_component": format!("http://www.w3.org/ns/shacl#Qualified{bound}CountConstraintComponent"),
                "shape_ref": "urn:P",
            });
            assert!(rows.contains(&expected), "{report}");
        }
        let pass = validate(dir.path(), e, &inclusive);
        assert_eq!(pass["conforms"], true, "{pass}");
        assert_eq!(pass["violations"], 0);
    }
}

#[test]
fn qualified_siblings_from_all_parents_can_abort_a_later_target() {
    let dir = tempdir().unwrap();
    let engine = build(
        dir.path(),
        "<urn:z> <urn:p> <urn:b> .",
        "turtle",
        "no-rules-v1",
    );
    let pack = dir.path().join("parents.pack");
    engine.save_pack(&pack).unwrap();
    let loaded = OntologyEngine::load_pack(&pack).unwrap();
    // The first focus has no values and always violates the minimum.
    // At z, either parent can supply a matching sibling on a different
    // path. A later failure must invalidate the entire two-focus report.
    let both: &[&str] = &["<urn:a>", "<urn:z>"];
    for (first, second, failure, expected) in [
        ("Child", "other", false, Some(&both[..1])),
        ("First", "other", false, Some(both)),
        ("Child", "b", false, Some(both)),
        ("First", "b", false, Some(both)),
        ("First", "b", true, None),
    ] {
        let ttl = format!(
            r#"
            @prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:P> a sh:PropertyShape; sh:targetNode <urn:a>, <urn:z>; sh:path <urn:p>;
                sh:qualifiedValueShape <urn:Child>; sh:qualifiedMinCount 1; sh:qualifiedValueShapesDisjoint true .
            <urn:Child> sh:nodeKind sh:IRI .
            <urn:ParentA> sh:property <urn:P>, <urn:Q> .
            <urn:Q> sh:path <urn:q>; sh:qualifiedValueShape <urn:{first}>; sh:qualifiedMinCount 0 .
            <urn:First> sh:hasValue <urn:b> .
            <urn:ParentZ> sh:property <urn:P>, <urn:R>, <urn:Repeat> .
            <urn:R> sh:path <urn:r>; sh:qualifiedValueShape <urn:Last>; sh:qualifiedMinCount 0 .
            <urn:Repeat> sh:path <urn:s>; sh:qualifiedValueShape <urn:Last>; sh:qualifiedMinCount 0 .
            <urn:Last> sh:hasValue <urn:{second}>;
                sh:sparql [ sh:select "SELECT $this (true AS ?failure) WHERE {{ FILTER({failure}) }}" ] .
            <urn:Unrelated> sh:property <urn:Other> .
            <urn:Other> sh:path <urn:p>; sh:qualifiedValueShape <urn:First>; sh:qualifiedMinCount 0 .
        "#
        );
        let shapes = [source(dir.path(), "parents.ttl", "turtle", &ttl)];
        for e in [&engine, &loaded] {
            let result = e.validate_shape_sources(&shapes, None, None, 64);
            match expected {
                None => assert!(result.unwrap_err().to_string().contains("failure=true")),
                Some(foci) => {
                    let report = result.unwrap();
                    assert_eq!(report["report"]["target_count"], 2);
                    assert_eq!(report["violations"], foci.len(), "{report}");
                    let rows = report["report"]["violations"].as_array().unwrap();
                    let actual: Vec<_> = rows
                        .iter()
                        .map(|r| r["focus_term"].as_str().unwrap())
                        .collect();
                    assert_eq!(actual, foci);
                }
            }
        }
    }
}

#[test]
fn composed_reports_keep_focus_and_custom_value_identity() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"<urn:a> <urn:p> <urn:x>, "urn:x", "urn:x"@fr ."#,
        "turtle",
        "no-rules-v1",
    );
    let pack = root.path().join("results.pack");
    engine.save_pack(&pack).unwrap();
    let loaded = OntologyEngine::load_pack(&pack).unwrap();
    let term_set = ["<urn:x>", r#""urn:x""#, r#""urn:x"@fr"#]
        .into_iter()
        .collect::<std::collections::BTreeSet<_>>();
    let focus = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:S> a sh:NodeShape; sh:targetObjectsOf <urn:p>;
          sh:sparql [ sh:select "SELECT $this WHERE { VALUES ?dup { 1 1 } }" ] .
    "#;
    let value = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix ex: <https://example.org/> .
        ex:S a sh:PropertyShape; sh:targetNode <urn:a>; sh:path <urn:p>; ex:deny true .
        ex:Check a sh:ConstraintComponent; sh:parameter [ sh:path ex:deny ];
          sh:validator [ sh:ask "ASK { FILTER (!$deny) }" ] .
    "#;
    for e in [&engine, &loaded] {
        let by_focus = validate(root.path(), e, focus);
        let by_value = validate(root.path(), e, value);
        assert_eq!(by_focus["report"]["target_count"], 3);
        assert_eq!(
            (&by_focus["violations"], &by_value["violations"]),
            (&serde_json::json!(3), &serde_json::json!(3)),
            "{by_focus} {by_value}"
        );
        for (report, display, term) in [
            (&by_focus, "focus_node", "focus_term"),
            (&by_value, "value", "value_term"),
        ] {
            let rows = report["report"]["violations"].as_array().unwrap();
            assert_eq!(rows.len(), 3);
            assert!(rows.iter().all(|r| r[display] == "urn:x"));
            assert_eq!(
                rows.iter()
                    .map(|r| r[term].as_str().unwrap())
                    .collect::<std::collections::BTreeSet<_>>(),
                term_set
            );
        }
    }
}

#[test]
fn visits_reuse_completed_pairs_only_within_one_validation() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:a> <urn:p> <urn:b> .",
        "turtle",
        "no-rules-v1",
    );
    let pack = root.path().join("visits.pack");
    engine.save_pack(&pack).unwrap();
    let loaded = OntologyEngine::load_pack(&pack).unwrap();
    // The sorted children visit A before B. B reuses A at the same focus,
    // so only two uncached frames are needed. Only b fails the leaf.
    let shared = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:R> a sh:NodeShape; sh:targetNode <urn:a>, <urn:b>; sh:node <urn:A>, <urn:B> .
        <urn:A> a sh:NodeShape; sh:hasValue <urn:a> .
        <urn:B> a sh:NodeShape; sh:node <urn:A> .
    "#;
    let cycle = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:R> a sh:NodeShape; sh:targetNode <urn:a>; sh:node <urn:B> .
        <urn:B> a sh:NodeShape; sh:node <urn:R> .
    "#;
    // A cold A at depth three must fail even after a successful request.
    let cold = shared.replace("sh:node <urn:A>, <urn:B>", "sh:node <urn:B>");
    for e in [&engine, &loaded] {
        let run = |ttl: &str, limit| {
            let shapes = source(root.path(), "visit.ttl", "turtle", ttl);
            e.validate_shape_sources(&[shapes], None, None, limit)
        };
        for _ in 0..2 {
            let result = run(shared, 2).unwrap();
            assert_eq!(result["report"]["target_count"], 2);
            assert_eq!(result["violations"], 1, "{result}");
            assert_eq!(result["report"]["violations"][0]["focus_term"], "<urn:b>");
            for (ttl, limit) in [(shared, 1), (cold.as_str(), 2)] {
                let error = run(ttl, limit).unwrap_err().to_string();
                assert!(
                    error.contains("validation depth budget exceeded"),
                    "{error}"
                );
            }
            let error = run(cycle, 2).unwrap_err().to_string();
            assert!(
                error.contains("recursive SHACL shape evaluation"),
                "{error}"
            );
        }
    }
}

#[test]
fn named_logical_members_keep_native_constraints_after_reload() {
    let dir = tempdir().unwrap();
    let engine = build(
        dir.path(),
        "<urn:f> <urn:p> <urn:y> .",
        "turtle",
        "no-rules-v1",
    );
    let pack = dir.path().join("logical.pack");
    engine.save_pack(&pack).unwrap();
    let loaded = OntologyEngine::load_pack(&pack).unwrap();
    let picked = std::collections::BTreeSet::from(["<urn:R>".to_owned()]);
    for e in [&engine, &loaded] {
        for (link, expected) in [
            ("sh:node <urn:L>", false),
            ("sh:and ([ sh:nodeKind sh:Literal ])", false),
            ("sh:and (<urn:L>)", false),
            ("sh:or (<urn:L>)", false),
            ("sh:xone (<urn:L>)", false),
            ("sh:or (<urn:L> <urn:Y>)", true),
            ("sh:and (<urn:Y> <urn:L>)", false),
            ("sh:xone (<urn:L> <urn:Y>)", true),
            ("sh:xone (<urn:Y> <urn:Y>)", false),
            ("sh:or (<urn:Nested>)", false),
            ("sh:and <urn:head>", false),
            ("sh:or (<urn:C>)", false),
            ("sh:in (<urn:f>)", true),
        ] {
            let ttl = format!(
                r#"
                @prefix sh: <http://www.w3.org/ns/shacl#> .
                @prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
                <urn:R> a sh:NodeShape; sh:targetNode <urn:f>; {link} .
                <urn:L> sh:nodeKind sh:Literal .
                <urn:Y> sh:nodeKind sh:IRI .
                <urn:C> sh:class <urn:Missing> .
                # An unrelated malformed declaration on a data value must not
                # be compiled as a referenced shape through sh:in.
                <urn:f> a sh:NodeShape; sh:datatype 3 .
                <urn:Nested> sh:and (<urn:Y> <urn:L>) .
                <urn:head> rdf:first <urn:Y>; rdf:rest <urn:tail> .
                <urn:tail> rdf:first <urn:L>; rdf:rest rdf:nil .
            "#
            );
            let shapes = source(dir.path(), "named.ttl", "turtle", &ttl);
            let r = e
                .validate_shape_sources(&[shapes], Some(&picked), None, 4)
                .unwrap();
            assert_eq!(r["conforms"], expected, "{link}: {r}");
            assert_eq!(r["violations"], usize::from(!expected), "{link}: {r}");
            assert_eq!(r["report"]["target_count"], 1);
        }
    }
}

#[test]
fn logical_lists_propagate_late_errors_and_keep_repeated_members() {
    let dir = tempdir().unwrap();
    let e = build(
        dir.path(),
        "<urn:f> <urn:p> <urn:y> .",
        "turtle",
        "no-rules-v1",
    );
    let run = |constraint: &str, depth| {
        let ttl = format!(
            r#"
            @prefix sh: <http://www.w3.org/ns/shacl#> .
            @prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
            <urn:R> a sh:NodeShape; sh:targetNode <urn:f>; {constraint} .
            <urn:Y> sh:hasValue <urn:f> .
            <urn:N> sh:hasValue <urn:other> .
            <urn:F> sh:sparql [sh:select "SELECT $this (true AS ?failure) WHERE {{}}"] .
            <urn:loop> rdf:first <urn:Y>; rdf:rest <urn:loop> .
        "#
        );
        e.validate_shape_sources(
            &[source(dir.path(), "logic.ttl", "turtle", &ttl)],
            None,
            None,
            depth,
        )
    };
    for (link, expected) in [
        ("sh:or (<urn:N> <urn:Y>)", true),
        ("sh:and (<urn:Y> <urn:N>)", false),
        ("sh:xone (<urn:Y> <urn:Y>)", false),
        ("sh:and (<urn:Y> <urn:Y>)", true),
        ("sh:or (<urn:N> <urn:N>)", false),
        ("sh:and ()", true),
        ("sh:or ()", false),
        ("sh:xone ()", false),
    ] {
        assert_eq!(run(link, 2).unwrap()["conforms"], expected, "{link}");
    }
    for (link, depth, reason) in [
        ("sh:or (<urn:Y> <urn:F>)", 2, "failure=true"),
        ("sh:and (<urn:N> <urn:F>)", 2, "failure=true"),
        ("sh:xone (<urn:Y> <urn:Y> <urn:F>)", 2, "failure=true"),
        ("sh:or (<urn:N> <urn:N> <urn:F>)", 2, "failure=true"),
        ("sh:or (<urn:Y> <urn:R>)", 2, "recursive SHACL"),
        ("sh:or (<urn:Y>)", 1, "depth budget"),
        ("sh:and <urn:loop>", 2, "invalid or oversized SHACL list"),
    ] {
        let err = run(link, depth).unwrap_err().to_string();
        assert!(err.contains(reason), "{link} {err}");
    }
    assert_eq!(
        run("sh:deactivated true; sh:or <urn:loop>", 1).unwrap()["conforms"],
        true
    );
}

#[test]
fn logical_list_keeps_the_exact_input_limit() {
    let dir = tempdir().unwrap();
    let engine = build(
        dir.path(),
        "<urn:f> <urn:p> <urn:y> .",
        "turtle",
        "no-rules-v1",
    );
    let run = |count| {
        let members = "<urn:Y> ".repeat(count);
        let ttl = format!(
            "@prefix sh: <http://www.w3.org/ns/shacl#> .\n\
             <urn:R> sh:targetNode <urn:f>; sh:and ({members}) .\n\
             <urn:Y> sh:hasValue <urn:f> ."
        );
        engine.validate_shape_sources(
            &[source(dir.path(), "list.ttl", "turtle", &ttl)],
            None,
            None,
            2,
        )
    };
    assert_eq!(run(256).unwrap()["conforms"], true);
    assert_eq!(
        run(257).unwrap_err().to_string(),
        "invalid or oversized SHACL list"
    );
}

#[test]
fn embedded_logical_shape_compiles_nested_iris_for_the_selected_root() {
    let dir = tempdir().unwrap();
    let e = build(
        dir.path(),
        r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:f> <urn:p> <urn:y> .
        <urn:R> a sh:NodeShape; sh:targetNode <urn:f>; sh:or (<urn:M>) .
        <urn:M> sh:and (<urn:L>) .
        <urn:L> sh:nodeKind sh:Literal .
    "#,
        "turtle",
        "no-rules-v1",
    );
    let pack = dir.path().join("embedded.pack");
    e.save_pack(&pack).unwrap();
    let loaded = OntologyEngine::load_pack(&pack).unwrap();
    let picked = std::collections::BTreeSet::from(["<urn:R>".to_owned()]);
    for engine in [&e, &loaded] {
        for selection in [Some(&picked), None, Some(&picked)] {
            let r = engine.validate(None, selection, None, 3).unwrap();
            assert_eq!(r["checked_shapes"], 1);
            assert_eq!(r["report"]["target_count"], 1);
            assert_eq!(r["conforms"], false);
            assert_eq!(r["violations"], 1);
            let row = &r["report"]["violations"][0];
            assert_eq!(row["source_shape"], "urn:R");
            assert_eq!(
                row["source_constraint_component"],
                "http://www.w3.org/ns/shacl#OrConstraintComponent"
            );
        }
    }
}

#[test]
fn nested_property_reports_keep_each_failing_value() {
    let root = tempdir().unwrap();
    let data = r#"<urn:a> <urn:p> <urn:x>, "urn:x", "urn:x"@fr, <urn:ok> ."#;
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:S> a sh:PropertyShape; sh:targetNode <urn:a>; sh:path <urn:p>;
          sh:node <urn:pass>; sh:not <urn:other>;
          sh:or (<urn:pass>); sh:and (<urn:pass>); sh:xone (<urn:pass>) .
        <urn:pass> sh:hasValue <urn:ok> .
        <urn:other> sh:not <urn:pass> .
    "#;
    let engine = build(
        root.path(),
        &format!("{data}\n{shapes}"),
        "turtle",
        "no-rules-v1",
    );
    let pack = root.path().join("nested.pack");
    engine.save_pack(&pack).unwrap();
    let loaded = OntologyEngine::load_pack(&pack).unwrap();
    let expected = ["Node", "Not", "Or", "And", "Xone"]
        .into_iter()
        .flat_map(|name| {
            ["<urn:x>", r#""urn:x""#, r#""urn:x"@fr"#].map(move |term| {
                (
                    format!("http://www.w3.org/ns/shacl#{name}ConstraintComponent"),
                    term,
                )
            })
        })
        .collect::<std::collections::BTreeSet<_>>();
    for e in [&engine, &loaded] {
        for result in [
            validate(root.path(), e, shapes),
            e.validate(None, None, None, 8).unwrap(),
        ] {
            let rows = result["report"]["violations"].as_array().unwrap();
            assert_eq!(result["report"]["target_count"], 1);
            assert_eq!(result["violations"], expected.len());
            assert_eq!(rows.len(), expected.len());
            let actual = rows
                .iter()
                .map(|row| {
                    assert_eq!(row["focus_term"], "<urn:a>");
                    assert_eq!(row["path"], "<urn:p>");
                    assert_eq!(row["source_shape"], "urn:S");
                    assert_eq!(row["value"], "urn:x");
                    (
                        row["source_constraint_component"]
                            .as_str()
                            .unwrap()
                            .to_owned(),
                        row["value_term"].as_str().unwrap(),
                    )
                })
                .collect::<std::collections::BTreeSet<_>>();
            assert_eq!(actual, expected);
        }
    }
}

#[test]
fn nested_property_failure_aborts_after_an_earlier_violation() {
    let root = tempdir().unwrap();
    let e = build(
        root.path(),
        "<urn:f> <urn:p> <urn:a>, <urn:z> .",
        "turtle",
        "no-rules-v1",
    );
    // The first value is nonconforming. The second causes an evaluation
    // error even though the first member of sh:and already rejected it.
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:S> a sh:PropertyShape; sh:targetNode <urn:f>; sh:path <urn:p>;
          sh:and ( [sh:hasValue <urn:other>] [sh:sparql [
            sh:select "SELECT $this (true AS ?failure) WHERE { FILTER ($this = <urn:z>) }"
          ]] ) .
    "#;
    let src = source(root.path(), "late.ttl", "turtle", shapes);
    let error = e.validate_shape_sources(&[src], None, None, 8).unwrap_err();
    assert!(error.to_string().contains("failure=true"), "{error}");
    let retry = validate(root.path(), &e, &shapes.replace("urn:z", "urn:absent"));
    assert_eq!(retry["violations"], 2);
}

#[test]
fn composed_parent_reuses_full_property_report_and_rejects_late_cycles() {
    let dir = tempdir().unwrap();
    let shapes = r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:R> a sh:PropertyShape; sh:path <urn:edge>; sh:targetNode <urn:f>;
          sh:property <urn:P>; sh:node <urn:N>; sh:or (<urn:N>); sh:not <urn:N> .
        <urn:P> a sh:PropertyShape; sh:path <urn:p>; sh:node <urn:L> .
        <urn:N> sh:property <urn:P> .
        <urn:L> sh:hasValue <urn:ok> .
    "#;
    let graph = format!("<urn:f> <urn:edge> <urn:x> . <urn:x> <urn:p> <urn:y> .\n{shapes}");
    let e = build(dir.path(), &graph, "turtle", "no-rules-v1");
    let pack = dir.path().join("composed.pack");
    e.save_pack(&pack).unwrap();
    let loaded = OntologyEngine::load_pack(&pack).unwrap();
    let sources = [source(dir.path(), "composed.ttl", "turtle", shapes)];
    // R -> P -> L finishes before R -> N -> P. Without reuse the
    // second path would need four levels. A fresh request must still pay for P.
    for engine in [&e, &loaded] {
        for embedded in [false, true] {
            let run = |depth| {
                if embedded {
                    engine.validate(None, None, None, depth)
                } else {
                    engine.validate_shape_sources(&sources, None, None, depth)
                }
            };
            let r = run(3).unwrap();
            assert_eq!(r["violations"], 3, "{r}");
            let rows = r["report"]["violations"].as_array().unwrap();
            for (shape, focus, path, term, component) in [
                ("urn:P", "<urn:x>", "<urn:p>", "<urn:y>", "Node"),
                ("urn:R", "<urn:f>", "<urn:edge>", "<urn:x>", "Node"),
                ("urn:R", "<urn:f>", "<urn:edge>", "<urn:x>", "Or"),
            ] {
                let cause = format!("http://www.w3.org/ns/shacl#{component}ConstraintComponent");
                assert!(
                    rows.iter().any(|row| row["source_shape"] == shape
                        && row["focus_term"] == focus
                        && row["path"] == path
                        && row["value_term"] == term
                        && row["source_constraint_component"] == cause),
                    "{r}"
                );
            }
            assert!(run(2).unwrap_err().to_string().contains("depth budget"));
            assert_eq!(run(3).unwrap(), r);
        }
        // The first target asks only for conformance. The second must
        // still recover Q's full child report, including its actual value.
        let replay = r#"
            @prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:A> a sh:NodeShape; sh:targetNode <urn:x>; sh:or (<urn:Q>) .
            <urn:B> a sh:NodeShape; sh:targetNode <urn:x>; sh:property <urn:Q> .
            <urn:Q> a sh:PropertyShape; sh:path <urn:p>; sh:node <urn:L> .
            <urn:L> sh:hasValue <urn:ok> .
        "#;
        let report = engine
            .validate_shape_sources(
                &[source(dir.path(), "replay.ttl", "turtle", replay)],
                None,
                None,
                3,
            )
            .unwrap();
        assert_eq!(report["violations"], 2, "{report}");
        let rows = report["report"]["violations"].as_array().unwrap();
        assert!(
            rows.iter()
                .any(|row| row["source_shape"] == "urn:A" && row["value_term"] == "<urn:x>"),
            "{report}"
        );
        assert!(
            rows.iter().any(|row| row["source_shape"] == "urn:Q"
                && row["focus_term"] == "<urn:x>"
                && row["path"] == "<urn:p>"
                && row["value_term"] == "<urn:y>"),
            "{report}"
        );

        let cycle = format!("{shapes}\n<urn:N> sh:node <urn:N> .");
        let err = engine
            .validate_shape_sources(
                &[source(dir.path(), "cycle.ttl", "turtle", &cycle)],
                None,
                None,
                3,
            )
            .unwrap_err();
        assert!(err.to_string().contains("recursive SHACL"), "{err}");
    }
}

#[test]
fn selected_property_keeps_native_sibling_constraints() {
    let dir = tempdir().unwrap();
    let data = "<urn:s> <urn:p> <urn:a> .";
    let engine = build(dir.path(), data, "turtle", "no-rules-v1");
    let pack = dir.path().join("siblings.pack");
    engine.save_pack(&pack).unwrap();
    let loaded = OntologyEngine::load_pack(&pack).unwrap();
    // The only value is an IRI. A sibling requiring a literal cannot exclude it.
    for (kind, bound, pass) in [
        ("Literal", "Min", true),
        ("IRI", "Min", false),
        ("Literal", "Max", false),
        ("IRI", "Max", true),
    ] {
        let limit = usize::from(bound == "Min");
        let ttl = format!(
            r#"
            @prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:R> a sh:NodeShape; sh:targetNode <urn:s>; sh:property <urn:P>, <urn:Q> .
            <urn:P> sh:path <urn:p>; sh:targetNode <urn:s>; sh:qualifiedValueShape <urn:A>;
                sh:qualifiedValueShapesDisjoint true; sh:qualified{bound}Count {limit} .
            <urn:A> sh:hasValue <urn:a> .
            <urn:Q> sh:path <urn:q>; sh:qualifiedValueShape <urn:B>; sh:qualifiedMinCount 0 .
            <urn:B> sh:nodeKind sh:{kind} .
        "#
        );
        let shapes = source(dir.path(), "siblings.ttl", "turtle", &ttl);
        for e in [&engine, &loaded] {
            for root in ["<urn:R>", "<urn:P>"] {
                let picked = std::collections::BTreeSet::from([root.to_owned()]);
                let input = std::slice::from_ref(&shapes);
                let result = e.validate_shape_sources(input, Some(&picked), None, 8);
                let r = result.unwrap();
                assert_eq!(r["report"]["target_count"], 1);
                assert_eq!(r["conforms"], pass, "{root} {bound} {kind}: {r}");
                assert_eq!(r["violations"], usize::from(!pass));
            }
        }
    }
}

#[test]
fn inverse_vector_keeps_both_optional_branches_and_cancels_middle_inverse() {
    let dir = tempdir().unwrap();
    let engine = build(
        dir.path(),
        "<urn:a> <urn:p> <urn:b> . <urn:c> <urn:q> <urn:b> ; <urn:r> <urn:d> .
         <urn:z> <urn:p> <urn:e> . <urn:d> <urn:q> <urn:e> .",
        "turtle",
        "no-rules-v1",
    );
    let saved = dir.path().join("path.pack");
    engine.save_pack(&saved).unwrap();
    let loaded = OntologyEngine::load_pack(&saved).unwrap();
    // d --^r--> c --q--> b --^p--> a. Skipping ^r gives d --q--> e --^p--> z.
    for path in [
        "[ sh:inversePath ( <urn:p> [ sh:inversePath <urn:q> ] [ sh:zeroOrOnePath <urn:r> ] ) ]",
        "( [ sh:zeroOrOnePath [ sh:inversePath <urn:r> ] ] <urn:q> [ sh:inversePath <urn:p> ] )",
    ] {
        let shapes = format!(
            "@prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:S> a sh:PropertyShape; sh:targetNode <urn:d>; sh:path {path};
                sh:minCount 2; sh:maxCount 2; sh:in ( <urn:a> <urn:z> ) ."
        );
        for e in [&engine, &loaded] {
            assert_eq!(validate(dir.path(), e, &shapes)["conforms"], true, "{path}");
            for missing in ["<urn:a>", "<urn:z>"] {
                let wrong = shapes.replace(missing, "<urn:wrong>");
                assert_eq!(
                    validate(dir.path(), e, &wrong)["conforms"],
                    false,
                    "{wrong}"
                );
            }
        }
    }
}

#[test]
fn native_values_preserve_lexical_identity_and_parent_visits() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"
        @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
        <urn:a> <urn:child> <urn:c> . <urn:b> <urn:child> <urn:c> .
        <urn:c> <urn:number> "07"^^xsd:integer, 7, 11.1 .
    "#,
        "turtle",
        "no-rules-v1",
    );
    let path = root.path().join("values.pack");
    engine.save_pack(&path).unwrap();
    let loaded = OntologyEngine::load_pack(&path).unwrap();
    for instance in [&engine, &loaded] {
        let shapes = r#"
            @prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:outer> a sh:PropertyShape ; sh:targetNode <urn:a>, <urn:b> ;
                sh:path <urn:child> ; sh:property <urn:n> .
            <urn:n> sh:path <urn:number> ; sh:nodeKind sh:IRI ; sh:pattern "^0" .
        "#;
        let result = validate(root.path(), instance, shapes);
        let rows = result["report"]["violations"].as_array().unwrap();
        assert_eq!(rows.len(), 10, "{result}");
        for origin in ["<urn:a>", "<urn:b>"] {
            let mut observed = std::collections::BTreeSet::new();
            for row in rows.iter().filter(|r| r["via"][0]["focus_term"] == origin) {
                assert_eq!(row["focus_term"], "<urn:c>");
                assert_eq!(row["source_shape"], "urn:n");
                assert_eq!(row["path"], "<urn:number>");
                observed.insert((
                    row["source_constraint_component"]
                        .as_str()
                        .unwrap()
                        .strip_prefix("http://www.w3.org/ns/shacl#")
                        .unwrap(),
                    row["value_term"].as_str().unwrap(),
                ));
            }
            let seven = r#""7"^^<http://www.w3.org/2001/XMLSchema#integer>"#;
            let decimal = r#""11.1"^^<http://www.w3.org/2001/XMLSchema#decimal>"#;
            assert_eq!(
                observed,
                std::collections::BTreeSet::from([
                    (
                        "NodeKindConstraintComponent",
                        r#""07"^^<http://www.w3.org/2001/XMLSchema#integer>"#
                    ),
                    ("NodeKindConstraintComponent", seven),
                    ("NodeKindConstraintComponent", decimal),
                    ("PatternConstraintComponent", seven),
                    ("PatternConstraintComponent", decimal),
                ])
            );
        }
    }
}

#[test]
fn closed_property_checks_each_value_and_language_ranges_use_subtags() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"
        <urn:a> <urn:child> <urn:c> .
        <urn:c> <urn:extra> 1, 2 ; <urn:label> "ok"@en-US, "bad"@eng, "none" .
    "#,
        "turtle",
        "no-rules-v1",
    );
    let report = validate(
        root.path(),
        &engine,
        r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:parent> a sh:PropertyShape ; sh:targetNode <urn:a> ; sh:path <urn:child> ;
           sh:closed true ; sh:property <urn:labelShape> .
        <urn:labelShape> sh:path <urn:label> ; sh:languageIn ( "EN" ) .
    "#,
    );
    let mut pairs: Vec<_> = report["report"]["violations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|row| {
            (
                row["path"].as_str().unwrap(),
                row["value_term"].as_str().unwrap(),
            )
        })
        .collect();
    pairs.sort();
    assert_eq!(
        pairs,
        [
            (
                "<urn:extra>",
                r#""1"^^<http://www.w3.org/2001/XMLSchema#integer>"#
            ),
            (
                "<urn:extra>",
                r#""2"^^<http://www.w3.org/2001/XMLSchema#integer>"#
            ),
            ("<urn:label>", r#""bad"@eng"#),
            ("<urn:label>", r#""none""#),
        ]
    );
}

#[test]
fn count_only_projection_matches_the_full_native_graph_at_every_focus() {
    let root = tempdir().unwrap();
    let data = r#"
        @prefix : <urn:> .
        :age <http://www.w3.org/2000/01/rdf-schema#subPropertyOf> :p .
        :one :age 7 . :two :p "x"@fr, "x"@en . :empty :other :item .
        :g { :one :p 7 . :blank :p _:b . }
        :h { :two :p "x"@fr . }
    "#;
    let engine = build(root.path(), data, "trig", "rdfs-supported-v1");
    let path = root.path().join("verified.pack");
    engine.save_pack(&path).unwrap();
    let full = OntologyEngine::load_pack(&path).unwrap();
    // Force the independent full-graph route on just one instance.
    assert_eq!(
        validate(
            root.path(),
            &full,
            r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:Seed> a sh:NodeShape; sh:targetNode <urn:one>; sh:class <urn:MissingSeedType> ."#
        )["conforms"],
        false
    );
    let roots = source(
        root.path(),
        "root.ttl",
        "turtle",
        r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:S> a sh:NodeShape; sh:targetNode <urn:one>, <urn:two>, <urn:empty>, <urn:blank>;
        sh:property <urn:C> ."#,
    );
    let counts = source(
        root.path(),
        "constraints.ttl",
        "turtle",
        r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:C> sh:path <urn:p>; sh:minCount 1; sh:maxCount 1 ."#,
    );
    let sources = [roots, counts];
    let selected = std::collections::BTreeSet::from(["<urn:S>".to_owned()]);
    let check = |e: &OntologyEngine, focus: Option<&str>| {
        e.validate_shape_sources(&sources, Some(&selected), focus, 64)
            .unwrap()
    };
    let all = check(&full, None);
    assert_eq!(all, check(&engine, None));
    assert_eq!(all["report"]["target_count"], 4);
    assert_eq!(all["violations"], 2, "{all}");
    for (focus, component) in [
        ("<urn:two>", Some("MaxCountConstraintComponent")),
        ("<urn:empty>", Some("MinCountConstraintComponent")),
        ("<urn:one>", None),
        ("<urn:blank>", None),
    ] {
        let local = check(&engine, Some(focus));
        assert_eq!(local, check(&full, Some(focus)));
        let expected: Vec<_> = all["report"]["violations"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|r| r["focus_term"] == focus)
            .collect();
        assert_eq!(local["report"]["violations"], serde_json::json!(expected));
        assert_eq!(local["conforms"], component.is_none());
        if let Some(component) = component {
            assert_eq!(expected.len(), 1);
            assert_eq!(expected[0]["source_shape"], "urn:C");
            assert_eq!(
                expected[0]["source_constraint_component"],
                format!("http://www.w3.org/ns/shacl#{component}")
            );
        }
    }
}

#[test]
fn embedded_projection_matches_the_full_union_across_foci() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"
        @prefix : <urn:> .
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        :alias <http://www.w3.org/2000/01/rdf-schema#subPropertyOf> :p .
        :a :alias 7 ; :link :child .
        :b :p "x"@fr, "x"@en ; :link :untyped .
        :g { :a :p 7 . :b :p "x"@fr . :child a :Expected . }
        :Count a sh:PropertyShape ; sh:targetNode :a, :b ;
            sh:path :p ; sh:minCount 1 ; sh:maxCount 1 .
        :Class a sh:PropertyShape ; sh:targetNode :a, :b ;
            sh:path :link ; sh:nodeKind sh:IRI ; sh:class :Expected .
        :Warm sh:targetNode :a ; sh:closed true .
        "#,
        "trig",
        "rdfs-supported-v1",
    );
    let validate = |shape: &str, component: &str| {
        let selected = std::collections::BTreeSet::from([shape.to_owned()]);
        let (reply, stages) = ontokiln::shacl::measure(|| {
            controlled::validate(
                &engine,
                None,
                Some(&selected),
                None,
                64,
                &Options::default(),
            )
        });
        assert_eq!(reply.report.status, Status::Complete);
        let report: Value = serde_json::from_slice(&reply.answer.unwrap()).unwrap();
        assert_eq!(report["report"]["target_count"], 2);
        assert_eq!(report["violations"], 1, "{report}");
        let row = &report["report"]["violations"][0];
        assert_eq!(row["focus_term"], "<urn:b>");
        assert_eq!(
            row["source_constraint_component"],
            format!("http://www.w3.org/ns/shacl#{component}ConstraintComponent")
        );
        (report, stages["native_graph_builds"].as_u64().unwrap())
    };
    let (projected, builds) = validate("<urn:Count>", "MaxCount");
    assert_eq!(builds, 0);
    let (projected_class, builds) = validate("<urn:Class>", "Class");
    assert_eq!(builds, 0);
    let warm = std::collections::BTreeSet::from(["<urn:Warm>".to_owned()]);
    let (report, stages) =
        ontokiln::shacl::measure(|| engine.validate(None, Some(&warm), None, 64).unwrap());
    assert_eq!(report["conforms"], false);
    assert_eq!(stages["native_graph_builds"], 1);
    assert_eq!(validate("<urn:Count>", "MaxCount"), (projected, 0));
    assert_eq!(validate("<urn:Class>", "Class"), (projected_class, 0));
}

#[test]
fn direct_projection_preserves_empty_and_invalid_foci_and_overlapping_class_paths() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"
        @prefix : <urn:> .
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
        @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
        :a a :typed ; rdfs:subClassOf :typed .
        :typed a :Expected .
        :Root sh:targetNode :absent, "literal"; sh:property :Property .
        :Property sh:path :p; sh:minCount 1 .
        :Node sh:targetNode "literal"; sh:maxCount 0 .
        :TypePath sh:targetNode :a; sh:path rdf:type; sh:class :Expected; sh:minCount 1 .
        :SubclassPath sh:targetNode :a; sh:path rdfs:subClassOf; sh:class :Expected; sh:minCount 1 .
        :Warm sh:targetNode :a; sh:closed true .
        "#,
        "turtle",
        "no-rules-v1",
    );
    let roots = [
        "<urn:Root>",
        "<urn:Node>",
        "<urn:TypePath>",
        "<urn:SubclassPath>",
    ]
    .map(str::to_owned)
    .into_iter()
    .collect();
    let check = || engine.validate(None, Some(&roots), None, 64).unwrap();
    let projected = check();
    let rows = projected["report"]["violations"].as_array().unwrap();
    assert_eq!(projected["report"]["target_count"], 5);
    let violations: std::collections::BTreeSet<_> = rows
        .iter()
        .map(|row| {
            (
                row["focus_term"].as_str().unwrap(),
                row["source_shape"].as_str().unwrap(),
                row["source_constraint_component"].as_str().unwrap(),
            )
        })
        .collect();
    assert_eq!(
        violations,
        std::collections::BTreeSet::from([
            (
                "<urn:absent>",
                "urn:Property",
                "http://www.w3.org/ns/shacl#MinCountConstraintComponent",
            ),
            (
                r#""literal""#,
                "urn:Node",
                "http://www.w3.org/ns/shacl#MaxCountConstraintComponent",
            ),
        ])
    );
    assert_eq!(rows.len(), 2);
    let warm = std::collections::BTreeSet::from(["<urn:Warm>".to_owned()]);
    let (_, stages) =
        ontokiln::shacl::measure(|| engine.validate(None, Some(&warm), None, 64).unwrap());
    assert_eq!(stages["native_graph_builds"], 1);
    assert_eq!(check(), projected);
}

#[test]
fn mixed_value_projection_matches_native_union_and_keeps_graph_dependencies() {
    let dir = tempdir().unwrap();
    let data = r#"
        @prefix : <urn:> .
        @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
        :derived <http://www.w3.org/2000/01/rdf-schema#subPropertyOf> :number .
        :a :derived "007"^^xsd:integer ; :link :child .
        :g { :child a :Expected . :b :number 20 ; :link :untyped . :a :text "a"@fr . }
        :h { :a :text "a"@fr, "x"@fr . :b :text "ab"@en . }
    "#;
    let engine = build(dir.path(), data, "trig", "rdfs-supported-v1");
    let path = dir.path().join("data.pack");
    engine.save_pack(&path).unwrap();
    let full = OntologyEngine::load_pack(&path).unwrap();
    let seed = r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
         <urn:Seed> a sh:NodeShape; sh:targetNode <urn:a>; sh:class <urn:MissingSeedType> ."#;
    assert_eq!(validate(dir.path(), &full, seed)["conforms"], false);
    let roots = source(
        dir.path(),
        "roots.ttl",
        "turtle",
        r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:R> a sh:NodeShape; sh:targetNode <urn:a>, <urn:b>, <urn:c>;
        sh:property <urn:N>, <urn:T>, <urn:L> ."#,
    );
    let rules = source(
        dir.path(),
        "rules.ttl",
        "turtle",
        r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix xsd: <http://www.w3.org/2001/XMLSchema#> .
        <urn:N> sh:path <urn:number>; sh:minCount 1; sh:maxCount 1;
            sh:datatype xsd:integer; sh:minInclusive 0; sh:maxExclusive 10;
            sh:minExclusive -1; sh:maxInclusive 9 .
        <urn:T> sh:path <urn:text>; sh:maxCount 2; sh:uniqueLang true;
            sh:minLength 2; sh:maxLength 2; sh:pattern "^a" .
        <urn:L> sh:path <urn:link>; sh:nodeKind sh:IRI; sh:in (<urn:child>) ."#,
    );
    let selected = std::collections::BTreeSet::from(["<urn:R>".to_owned()]);
    let sources = [roots, rules];
    let check = |engine: &OntologyEngine, focus| {
        engine
            .validate_shape_sources(&sources, Some(&selected), focus, 64)
            .unwrap()
    };
    let all = check(&full, None);
    assert_eq!(check(&engine, None), all);
    assert_eq!(all["report"]["target_count"], 3);
    let rows = all["report"]["violations"].as_array().unwrap();
    for (focus, component) in [
        ("<urn:a>", "PatternConstraintComponent"),
        ("<urn:b>", "MaxExclusiveConstraintComponent"),
        ("<urn:c>", "MinCountConstraintComponent"),
    ] {
        let local = check(&engine, Some(focus));
        assert_eq!(local, check(&full, Some(focus)));
        let expected: Vec<_> = rows
            .iter()
            .filter(|row| row["focus_term"] == focus)
            .collect();
        assert_eq!(local["report"]["violations"], serde_json::json!(expected));
        assert!(
            expected.iter().any(|row| row["source_constraint_component"]
                == format!("http://www.w3.org/ns/shacl#{component}")),
            "{local}"
        );
    }
    // This constraint cannot be answered by the link triples alone.
    let class = r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:Class> a sh:PropertyShape; sh:targetNode <urn:a>, <urn:b>;
            sh:path <urn:link>; sh:nodeKind sh:IRI; sh:class <urn:Expected> ."#;
    let report = validate(dir.path(), &engine, class);
    assert_eq!(report, validate(dir.path(), &full, class));
    assert_eq!(report["violations"], 1, "{report}");
    assert_eq!(report["report"]["violations"][0]["focus_term"], "<urn:b>");
    assert_eq!(
        report["report"]["violations"][0]["value_term"],
        "<urn:untyped>"
    );
    assert_eq!(check(&engine, None), all);
}

#[test]
fn duplicate_language_diagnostics_order_whole_literals_within_each_language() {
    let dir = tempdir().unwrap();
    let engine = build(
        dir.path(),
        r#"
        <urn:a> <urn:p> "z"@en, "a, b"@en, "x"@fr, "b"@fr, "bon"@es .
    "#,
        "turtle",
        "no-rules-v1",
    );
    let rules = r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:U> a sh:PropertyShape; sh:path <urn:p>; sh:targetNode <urn:a>; sh:uniqueLang true ."#;
    for _ in 0..8 {
        let report = validate(dir.path(), &engine, rules);
        let mut messages = report["report"]["violations"]
            .as_array()
            .unwrap()
            .iter()
            .map(|row| row["message"].as_str().unwrap())
            .collect::<Vec<_>>();
        messages.sort();
        assert_eq!(
            messages,
            [
                r#"Unique lang failed for lang en with values: "a, b"@en, "z"@en"#,
                r#"Unique lang failed for lang fr with values: "b"@fr, "x"@fr"#,
            ]
        );
    }
}

#[test]
fn traced_reports_keep_definition_scopes_and_exact_physical_sources() {
    use ontokiln::engine::provenance;
    use serde_json::json;
    let dir = tempdir().unwrap();
    let root = dir.path();
    let data = [
        source(
            root,
            "a.trig",
            "trig",
            r#"<urn:g> { <urn:s> <urn:p> "01" . }"#,
        ),
        source(
            root,
            "b.trig",
            "trig",
            r#"<urn:g> { <urn:s> <urn:p> "01" . }
              <urn:s> <urn:p> "01" ."#,
        ),
        source(root, "c.ttl", "turtle", r#"<urn:s> <urn:p> "1" ."#),
    ];
    let shapes = [
        source(
            root,
            "root.ttl",
            "turtle",
            r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:S> a sh:NodeShape; sh:targetNode <urn:s>; sh:property <urn:P>, _:x .
            <urn:P> sh:path <urn:p> .
            _:x sh:path <urn:missing>; sh:minCount 1 ."#,
        ),
        source(
            root,
            "rules.ttl",
            "turtle",
            r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:P> sh:nodeKind sh:IRI .
            <urn:S> sh:property _:x .
            _:x sh:path <urn:alsoMissing>; sh:minCount 1 ."#,
        ),
    ];
    let (engine, _) = OntologyEngine::build(&data, "no-rules-v1", &[]).unwrap();
    let pack = root.join("p.pack");
    engine.save_pack(&pack).unwrap();
    let plain = engine
        .validate_shape_sources(&shapes, None, None, 64)
        .unwrap();
    let traced = provenance::validate(&engine, Some(&shapes), None, None, 64).unwrap();
    let reloaded = OntologyEngine::load_pack(&pack).unwrap();
    let selected = ["<urn:S>".to_owned()].into_iter().collect();
    let local = provenance::validate(
        &reloaded,
        Some(&shapes),
        Some(&selected),
        Some("<urn:s>"),
        64,
    )
    .unwrap();
    assert_eq!(local, traced);
    let report = &traced["report"];
    let catalog = &report["provenance"]["documents"];
    assert_eq!(catalog.as_object().unwrap().len(), 5);
    for (n, doc) in data.iter().enumerate() {
        assert_eq!(catalog[format!("pack:{n}")]["document_id"], doc.document_id);
        assert_eq!(catalog[format!("pack:{n}")]["sha256"], doc.expected_sha256);
    }
    for (n, doc) in shapes.iter().enumerate() {
        assert_eq!(
            catalog[format!("shapes:{n}")]["sha256"],
            doc.expected_sha256
        );
    }
    let rows = report["violations"].as_array().unwrap();
    assert_eq!(rows.len(), 4);
    let by_value = |v: &str| &rows.iter().find(|r| r["value_term"] == v).unwrap()["provenance"];
    let first = by_value("\"01\"");
    assert_eq!(first["shape_documents"], json!(["shapes:0", "shapes:1"]));
    assert_eq!(first["data"]["status"], "matched");
    let matches = first["data"]["quads"].as_array().unwrap();
    assert_eq!(matches.len(), 2);
    assert!(matches.contains(
        &json!({"graph_term":"<urn:g>", "asserted":true, "documents":["pack:0","pack:1"]})
    ));
    assert!(matches.contains(&json!({"graph_term":null, "asserted":true, "documents":["pack:1"]})));
    assert_eq!(
        by_value("\"1\"")["data"]["quads"],
        json!([{"graph_term":null,"asserted":true,"documents":["pack:2"]}])
    );
    for (path, doc) in [
        ("<urn:missing>", "shapes:0"),
        ("<urn:alsoMissing>", "shapes:1"),
    ] {
        let row = rows.iter().find(|r| r["path"] == path).unwrap();
        assert_eq!(row["provenance"]["shape_documents"], json!([doc]));
        assert_eq!(
            row["provenance"]["data"],
            json!({"status":"no_value","quads":[]})
        );
    }
    let mut stripped = traced;
    stripped["report"]
        .as_object_mut()
        .unwrap()
        .remove("provenance");
    for row in stripped["report"]["violations"].as_array_mut().unwrap() {
        row.as_object_mut().unwrap().remove("provenance");
    }
    assert_eq!(stripped, plain);
    fs::write(&shapes[1].path, "").unwrap();
    let error = provenance::validate(&engine, Some(&shapes), None, None, 64).unwrap_err();
    assert!(error.to_string().contains("digest mismatch"));
}

#[test]
fn embedded_provenance_does_not_invent_an_assertion_for_an_inference() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
        <urn:child> rdfs:subPropertyOf <urn:parent> .
        <urn:s> <urn:child> "text" .
        <urn:S> a sh:PropertyShape; sh:targetNode <urn:s>; sh:path <urn:parent>; sh:nodeKind sh:IRI .
    "#,
        "turtle",
        "rdfs-supported-v1",
    );
    let outcome = ontokiln::engine::provenance::validate(&engine, None, None, None, 64).unwrap();
    assert_eq!(outcome["violations"], 1);
    let row = &outcome["report"]["violations"][0]["provenance"];
    assert_eq!(row["shape_documents"], serde_json::json!(["pack:0"]));
    assert_eq!(
        row["data"]["quads"],
        serde_json::json!([{"graph_term":null, "asserted":false, "documents":[]}])
    );
}

#[test]
fn traced_comparisons_and_computed_results_do_not_widen_missing_terms() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let engine = build(
        root,
        "<urn:s> <urn:p> 7; <urn:q> 2 .",
        "turtle",
        "no-rules-v1",
    );
    let shapes = [
        source(
            root,
            "root.ttl",
            "turtle",
            r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:S> a sh:NodeShape; sh:targetNode <urn:s>; sh:property <urn:P>; sh:sparql <urn:C> .
            <urn:P> sh:path <urn:p>; sh:equals <urn:q> ."#,
        ),
        source(
            root,
            "constraint.ttl",
            "turtle",
            r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:C> sh:select "SELECT $this (<urn:p> AS ?path) (99 AS ?value) WHERE { }" ."#,
        ),
    ];
    let traced =
        ontokiln::engine::provenance::validate(&engine, Some(&shapes), None, None, 64).unwrap();
    let rows = traced["report"]["violations"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    let find = |n: &str| &rows.iter().find(|r| r["value"] == n).unwrap()["provenance"];
    assert_eq!(find("2")["data"]["status"], "no_match");
    assert_eq!(find("2")["comparison"]["status"], "matched");
    assert_eq!(find("7")["data"]["status"], "matched");
    assert_eq!(find("7")["comparison"]["status"], "no_match");
    let computed = find("99");
    assert_eq!(computed["shape_documents"], serde_json::json!(["shapes:0"]));
    assert_eq!(
        computed["constraint_documents"],
        serde_json::json!(["shapes:1"])
    );
    assert_eq!(computed["data"]["status"], "no_match");
}

#[test]
fn traced_closed_shapes_use_the_value_subject_and_paths_do_not_fake_edges() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let engine = build(
        root,
        "<urn:a> <urn:child> <urn:b> . <urn:b> <urn:extra> 42 .",
        "turtle",
        "no-rules-v1",
    );
    let shapes = source(
        root,
        "rules.ttl",
        "turtle",
        r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:P> a sh:PropertyShape; sh:targetNode <urn:a>; sh:path <urn:child>; sh:closed true .
        <urn:Q> a sh:PropertyShape; sh:targetNode <urn:a>; sh:path ( <urn:child> <urn:extra> ); sh:nodeKind sh:IRI .
    "#,
    );
    let outcome =
        ontokiln::engine::provenance::validate(&engine, Some(&[shapes]), None, None, 64).unwrap();
    let rows = outcome["report"]["violations"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    let closed = rows.iter().find(|r| r["source_shape"] == "urn:P").unwrap();
    assert_eq!(closed["focus_term"], "<urn:a>");
    assert_eq!(closed["subject_term"], "<urn:b>");
    assert_eq!(closed["provenance"]["data"]["status"], "matched");
    let sequence = rows.iter().find(|r| r["source_shape"] == "urn:Q").unwrap();
    assert_eq!(sequence["provenance"]["data"]["status"], "no_direct_path");
}

#[test]
fn logical_datatype_branches_preserve_full_reports_and_provenance() {
    use ontokiln::{engine::provenance, shacl};
    let dir = tempdir().unwrap();
    let engine = build(
        dir.path(),
        include_str!("fixtures/bound_slot/sources.ttl"),
        "turtle",
        "no-rules-v1",
    );
    let pack = dir.path().join("source.pack");
    engine.save_pack(&pack).unwrap();
    let projected = OntologyEngine::load_pack(&pack).unwrap();
    // A non-local component must still use the full data graph, even as
    // the second branch of an OR whose first branch already passed.
    let seed = r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:S> a sh:NodeShape; sh:targetNode <urn:example:text>;
                  sh:or ( [ sh:nodeKind sh:IRI ] [ sh:class <urn:Missing> ] ) ."#;
    let (out, stats) = shacl::measure(|| validate(dir.path(), &engine, seed));
    assert_eq!(out["conforms"], true);
    assert_eq!(stats["native_graph_builds"], 1);
    let shapes = [source(
        dir.path(),
        "or.ttl",
        "turtle",
        include_str!("fixtures/bound_slot/shape.ttl"),
    )];
    let selected = std::collections::BTreeSet::from(["<urn:example:SourceShape>".to_owned()]);
    for (name, components) in [
        ("text", &[][..]),
        ("typed", &[]),
        ("empty", &["MinLength"][..]),
        ("number", &["Or"][..]),
        ("resource", &["NodeKind", "Or"][..]),
    ] {
        let focus = format!("<urn:example:{name}>");
        let check = |e: &OntologyEngine| {
            provenance::validate(e, Some(&shapes), Some(&selected), Some(&focus), 64).unwrap()
        };
        let (local, stats) = shacl::measure(|| check(&projected));
        assert_eq!(stats["native_graph_builds"], 0);
        assert_eq!(local, check(&engine), "{name}");
        assert_eq!(local["conforms"], components.is_empty());
        assert_eq!(local["report"]["target_count"], 1);
        let rows = local["report"]["violations"].as_array().unwrap();
        assert_eq!(rows.len(), components.len(), "{local}");
        for component in components {
            let code = format!("http://www.w3.org/ns/shacl#{component}ConstraintComponent");
            let row = rows
                .iter()
                .find(|r| r["source_constraint_component"] == code)
                .unwrap();
            assert_eq!(row["focus_term"], focus);
            assert_eq!(row["path"], "<urn:example:sourceUri>");
            assert_eq!(
                row["provenance"]["shape_documents"],
                serde_json::json!(["shapes:0"])
            );
            assert_eq!(row["provenance"]["data"]["status"], "matched");
        }
    }
}

#[test]
fn runtime_validation_budget_distinguishes_cold_graph_constraints_and_reports() {
    use ontokiln::engine::controlled::{RuntimeLimit, RuntimeOptions};

    let root = tempdir().unwrap();
    let build_engine = || {
        build(
            root.path(),
            "<urn:s> <urn:p> <urn:o> .",
            "turtle",
            "no-rules-v1",
        )
    };
    let shapes = Graph {
        triples: [("targetNode", "<urn:s>"), ("class", "<urn:Expected>")]
            .map(|(local, object)| {
                [
                    "<urn:Shape>".into(),
                    format!("<http://www.w3.org/ns/shacl#{local}>"),
                    object.into(),
                ]
            })
            .into_iter()
            .collect(),
    };
    let run = |engine: &OntologyEngine, limit| {
        let mut options = RuntimeOptions::default();
        options.max_native_shacl_work = limit;
        options.execution.max_scan_rows = Some(0);
        options.execution.max_buffered_rows = Some(0);
        options.execution.allow_truncation = true;
        controlled::validate_with_runtime_limits(engine, Some(&shapes), None, None, 64, &options)
    };
    let engine = build_engine();
    let cold = run(&engine, None);
    assert_eq!(cold.response.report.status, Status::Complete, "{cold:?}");
    assert!(
        cold.runtime.shacl_graph_work >= engine.pack().quad_count() + engine.pack().term_count()
    );
    assert_eq!(cold.runtime.shacl_constraint_work, 1);
    assert!(cold.runtime.shacl_report_work > 0);
    assert_eq!(cold.response.report.scan_rows, 0);
    let cold_answer = cold.response.answer.unwrap();
    let report: Value = serde_json::from_slice(&cold_answer).unwrap();
    assert_eq!(report["violations"], 1);
    assert_eq!(
        report["report"]["violations"][0]["source_constraint_component"],
        "http://www.w3.org/ns/shacl#ClassConstraintComponent"
    );

    let cold_total = cold.runtime.shacl_graph_work
        + cold.runtime.shacl_constraint_work
        + cold.runtime.shacl_report_work;
    let exact = run(&build_engine(), Some(cold_total));
    assert_eq!(exact.response.report.status, Status::Complete, "{exact:?}");
    assert_eq!(exact.response.answer.as_ref(), Some(&cold_answer));

    let fresh = build_engine();
    let refused = run(&fresh, Some(cold.runtime.shacl_graph_work - 1));
    assert_eq!(refused.response.report.status, Status::Failed);
    assert_eq!(
        refused.runtime.exhausted,
        Some(RuntimeLimit::NativeShaclWork)
    );
    assert_eq!(refused.runtime.shacl_constraint_work, 0);
    assert!(refused.response.answer.is_none());
    let retried = run(&fresh, Some(cold_total));
    assert_eq!(
        retried.response.report.status,
        Status::Complete,
        "{retried:?}"
    );
    assert_eq!(retried.response.answer.as_ref(), Some(&cold_answer));

    let warm_total = cold.runtime.shacl_constraint_work + cold.runtime.shacl_report_work;
    let refused = run(&engine, Some(warm_total - 1));
    assert_eq!(refused.runtime.shacl_graph_work, 0);
    assert_eq!(refused.runtime.shacl_constraint_work, 1);
    assert_eq!(
        refused.runtime.exhausted,
        Some(RuntimeLimit::NativeShaclWork)
    );
    assert!(refused.response.answer.is_none());
    let warm = run(&engine, Some(warm_total));
    assert_eq!(warm.runtime.shacl_graph_work, 0);
    assert_eq!(warm.response.answer.as_ref(), Some(&cold_answer));
}

#[test]
fn embedded_class_projection_charges_type_and_subclass_candidates_before_reading() {
    use ontokiln::engine::controlled::{RuntimeLimit, RuntimeOptions};

    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
        <urn:Check> a sh:PropertyShape ; sh:targetNode <urn:root> ;
            sh:path <urn:link> ; sh:class <urn:Expected> .
        <urn:root> <urn:link> <urn:child> .
        <urn:child> a <urn:Actual>, <urn:Other> .
        <urn:Actual> rdfs:subClassOf <urn:Expected> .
        <urn:g> {
            <urn:child> a <urn:Actual> .
            <urn:Actual> rdfs:subClassOf <urn:Expected> .
        }
        "#,
        "trig",
        "no-rules-v1",
    );
    let run = |limit| {
        let mut options = RuntimeOptions::default();
        options.max_native_shacl_work = limit;
        controlled::validate_with_runtime_limits(&engine, None, None, None, 64, &options)
    };
    let cold = run(None);
    assert_eq!(cold.response.report.status, Status::Complete, "{cold:?}");
    let answer = cold.response.answer.unwrap();
    assert_eq!(
        serde_json::from_slice::<Value>(&answer).unwrap()["conforms"],
        true
    );

    // One projected value and three physical type rows fit. Two subclass
    // rows would exceed the same request budget before native evaluation.
    let refused = run(Some(5));
    assert_eq!(refused.response.report.status, Status::Failed);
    assert_eq!(
        refused.runtime.exhausted,
        Some(RuntimeLimit::NativeShaclWork)
    );
    assert_eq!(refused.runtime.shacl_graph_work, 4);
    assert_eq!(refused.runtime.shacl_constraint_work, 0);
    assert!(refused.response.answer.is_none());

    let exact = run(Some(7));
    assert_eq!(exact.response.report.status, Status::Complete, "{exact:?}");
    assert_eq!(exact.runtime.shacl_graph_work, 6);
    assert_eq!(exact.runtime.shacl_constraint_work, 1);
    assert_eq!(exact.response.answer.as_ref(), Some(&answer));
}

#[test]
fn native_constraint_admission_charges_the_values_for_each_component() {
    use ontokiln::engine::controlled::{RuntimeLimit, RuntimeOptions};

    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"<urn:s> <urn:p> "a", "ab", "abc" ."#,
        "turtle",
        "no-rules-v1",
    );
    let shapes = Graph {
        triples: [
            ("targetNode", "<urn:s>"),
            ("path", "<urn:p>"),
            ("datatype", "<http://www.w3.org/2001/XMLSchema#integer>"),
            ("nodeKind", "<http://www.w3.org/ns/shacl#IRI>"),
        ]
        .map(|(local, object)| {
            [
                "<urn:Shape>".into(),
                format!("<http://www.w3.org/ns/shacl#{local}>"),
                object.into(),
            ]
        })
        .into_iter()
        .collect(),
    };
    let run = |limit| {
        let mut options = RuntimeOptions::default();
        options.max_native_shacl_work = limit;
        controlled::validate_with_runtime_limits(&engine, Some(&shapes), None, None, 64, &options)
    };
    let warmup = run(None);
    assert_eq!(
        warmup.response.report.status,
        Status::Complete,
        "{warmup:?}"
    );
    let warm = run(None);
    assert_eq!(warm.response.report.status, Status::Complete, "{warm:?}");
    assert_eq!(warm.runtime.shacl_constraint_work, 6);
    let expected = warm.response.answer.unwrap();
    let report: Value = serde_json::from_slice(&expected).unwrap();
    assert_eq!(report["violations"], 6);

    let gate = warm.runtime.shacl_graph_work + 3;
    let refused = run(Some(gate));
    assert_eq!(
        refused.runtime.exhausted,
        Some(RuntimeLimit::NativeShaclWork)
    );
    assert_eq!(refused.runtime.shacl_constraint_work, 3);
    assert_eq!(refused.runtime.shacl_report_work, 0);
    assert!(refused.response.answer.is_none());

    let exact = run(Some(
        warm.runtime.shacl_graph_work + 6 + warm.runtime.shacl_report_work,
    ));
    assert_eq!(exact.response.report.status, Status::Complete, "{exact:?}");
    assert_eq!(exact.response.answer.as_ref(), Some(&expected));
}

#[test]
fn native_batch_uses_request_work_without_partial_delivery() {
    use ontokiln::engine::controlled::RuntimeOptions;
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        "<urn:s> <urn:p> <urn:o> .",
        "turtle",
        "no-rules-v1",
    );
    let shapes = Graph {
        triples: [("targetNode", "<urn:s>"), ("class", "<urn:Expected>")]
            .map(|(key, v)| {
                [
                    "<urn:Shape>".into(),
                    format!("<http://www.w3.org/ns/shacl#{key}>"),
                    v.into(),
                ]
            })
            .into_iter()
            .collect(),
    };
    let run = |cap| {
        let mut options = RuntimeOptions::default();
        options.max_total_work = cap;
        controlled::validate_with_runtime_limits(&engine, Some(&shapes), None, None, 64, &options)
    };
    assert_eq!(run(None).response.report.status, Status::Complete);
    let witness = run(None);
    let n = usize::try_from(witness.total_work()).unwrap();
    assert!(n > 0);
    assert_eq!(run(Some(n)).response.answer, witness.response.answer);
    let short = run(Some(n - 1));
    assert!(short.total_work_exceeded() && short.response.answer.is_none());
    assert!(short.total_work() < n as u128);
}

#[test]
fn singleton_success_keeps_shape_scope_and_every_failing_focus() {
    let root = tempdir().unwrap();
    let engine = build(
        root.path(),
        r#"<urn:a> <urn:p> <urn:x> . <urn:b> <urn:p> <urn:x> .
        <urn:c> <urn:p> "x" . <urn:d> <urn:p> "x" ."#,
        "turtle",
        "no-rules-v1",
    );
    let shapes = r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:one> a sh:PropertyShape ; sh:targetSubjectsOf <urn:p> ;
            sh:path <urn:p> ; sh:nodeKind sh:IRI .
        <urn:two> a sh:PropertyShape ; sh:targetSubjectsOf <urn:p> ;
            sh:path <urn:p> ; sh:nodeKind sh:Literal ."#;
    let result = validate(root.path(), &engine, shapes);
    assert_eq!(result["violations"], 4);
    let rows = result["report"]["violations"].as_array().unwrap();
    for (focus, shape) in [
        ("urn:a", "urn:two"),
        ("urn:b", "urn:two"),
        ("urn:c", "urn:one"),
        ("urn:d", "urn:one"),
    ] {
        assert!(
            rows.iter()
                .any(|row| row["focus_node"] == focus && row["source_shape"] == shape),
            "{rows:?}"
        );
    }
}
