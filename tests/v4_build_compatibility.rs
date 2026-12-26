//! Public build entry points preserve RDF semantics, provenance and Pack v4 bytes.
use ontokiln::engine::OntologyEngine;
use ontokiln_compiler::v4::{Source, SourceSelection, compile_sources, prepare_sources};
use ontokiln_compiler::v4_materialize::{Rule, materialize};
use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4, View};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fs;
use std::path::Path;
use tempfile::tempdir;

fn source(root: &Path, name: &str, document: &str, format: &str, rdf: &str) -> Source {
    let path = root.join(name);
    fs::write(&path, rdf).unwrap();
    Source {
        path,
        document_id: document.into(),
        format: format.into(),
        expected_sha256: format!("{:x}", Sha256::digest(rdf.as_bytes())),
        base_iri: None,
    }
}

fn physical_row(pack: &PackV4, subject: &str, predicate: &str, object: &str, graph: u32) -> usize {
    let expected = [
        graph,
        pack.term_id(subject).unwrap(),
        pack.term_id(predicate).unwrap(),
        pack.term_id(object).unwrap(),
    ];
    (0..pack.quad_count())
        .find(|&row| pack.quad(row) == Some(expected))
        .unwrap()
}

#[test]
fn compilation_retains_source_order_blank_scope_named_graphs_and_lexical_terms() {
    let root = tempdir().unwrap();
    let sources = vec![
        source(
            root.path(),
            "z.ttl",
            "z-document",
            "turtle",
            r#"
                _:shared <urn:p> <urn:left> .
                <urn:shared> <urn:p> <urn:value> .
                <urn:lexical> <urn:p> "01"^^<http://www.w3.org/2001/XMLSchema#integer> .
            "#,
        ),
        source(
            root.path(),
            "a.trig",
            "a-document",
            "trig",
            "<urn:g> { _:shared <urn:p> <urn:right> . <urn:shared> <urn:p> <urn:value> . }",
        ),
        source(
            root.path(),
            "m.nt",
            "m-document",
            "ntriples",
            "<urn:shared> <urn:p> <urn:value> .\n<urn:language> <urn:p> \"bonjour\"@fr .",
        ),
    ];
    let pack = compile_sources(&sources).unwrap();
    assert_eq!(pack.quad_count(), 6);
    assert_eq!(
        pack.union_triples(None, None, None, View::Asserted).count(),
        5
    );
    assert_eq!(
        pack.metadata()
            .documents
            .iter()
            .map(|document| document.document_id.as_str())
            .collect::<Vec<_>>(),
        ["z-document", "a-document", "m-document"]
    );
    assert!(pack.term_id("_:f0n0").is_some());
    assert!(pack.term_id("_:f1n0").is_some());
    assert!(
        pack.term_id("\"01\"^^<http://www.w3.org/2001/XMLSchema#integer>")
            .is_some()
    );
    assert!(pack.term_id("\"bonjour\"@fr").is_some());
    let default = physical_row(
        &pack,
        "<urn:shared>",
        "<urn:p>",
        "<urn:value>",
        DEFAULT_GRAPH,
    );
    let named = physical_row(
        &pack,
        "<urn:shared>",
        "<urn:p>",
        "<urn:value>",
        pack.term_id("<urn:g>").unwrap(),
    );
    assert_eq!(pack.sources(default), Some([0, 2].as_slice()));
    assert_eq!(pack.sources(named), Some([1].as_slice()));
    assert!(pack.is_asserted(default) && pack.is_asserted(named));
}

fn reach_rules() -> Vec<Rule> {
    vec![
        Rule {
            rule_id: "seed".into(),
            head: vec!["?s".into(), "<urn:reach>".into(), "?o".into()],
            body: vec![vec!["?s".into(), "<urn:edge>".into(), "?o".into()]],
            filters: vec![],
        },
        Rule {
            rule_id: "recursive".into(),
            head: vec!["?s".into(), "<urn:reach>".into(), "?o".into()],
            body: vec![
                vec!["?s".into(), "<urn:reach>".into(), "?middle".into()],
                vec!["?middle".into(), "<urn:edge>".into(), "?o".into()],
            ],
            filters: vec![],
        },
    ]
}

#[test]
fn public_build_and_compile_materialize_paths_keep_the_same_complete_pack() {
    // Exercise both an added rule constant and a constant already in the input dictionary.
    for existing_constant in [false, true] {
        let root = tempdir().unwrap();
        let mut data = String::from(
            "<urn:a> <urn:edge> <urn:b> .\n<urn:b> <urn:edge> <urn:c> .\n<urn:c> <urn:edge> <urn:a> .",
        );
        if existing_constant {
            data.push_str("\n<urn:sentinel> <urn:reach> <urn:sentinel> .");
        }
        let sources = [
            source(root.path(), "cycle.nt", "cycle", "ntriples", &data),
            source(
                root.path(),
                "isolated.trig",
                "isolated",
                "trig",
                "<urn:g> { <urn:a> <urn:edge> <urn:outside> . }",
            ),
        ];
        let rules = reach_rules();
        let compiled = compile_sources(&sources).unwrap();
        let (materialized, direct_stats) = materialize(compiled, "datalog-v1", &rules).unwrap();
        let (engine, build_stats) = OntologyEngine::build(&sources, "datalog-v1", &rules).unwrap();
        assert_eq!(build_stats, direct_stats);
        assert_eq!(
            build_stats.explicit_facts,
            4 + usize::from(existing_constant)
        );
        assert_eq!(build_stats.inferred_facts, 9);
        assert!(build_stats.fixpoint_iterations > 1);
        assert_eq!(engine.pack().metadata(), materialized.metadata());
        let predicate = engine.pack().term_id("<urn:reach>").unwrap();
        assert_eq!(
            engine
                .pack()
                .union_triples(None, Some(predicate), None, View::Inferred)
                .count(),
            9
        );
        let answer: Value = serde_json::from_slice(
            &engine.query(
                "SELECT ?s ?o WHERE { ?s <urn:reach> ?o FILTER(?s IN (<urn:a>, <urn:b>, <urn:c>)) } ORDER BY ?s ?o",
                View::Closure,
            ).unwrap(),
        ).unwrap();
        let expected: Vec<_> = ["urn:a", "urn:b", "urn:c"]
            .into_iter()
            .flat_map(|s| {
                ["urn:a", "urn:b", "urn:c"].into_iter().map(
                    move |o| json!({"s":{"type":"uri","value":s},"o":{"type":"uri","value":o}}),
                )
            })
            .collect();
        assert_eq!(answer["results"]["bindings"], json!(expected));
        let public_path = root.path().join("public.pack");
        let direct_path = root.path().join("direct.pack");
        engine.save_pack(&public_path).unwrap();
        materialized.save(&direct_path).unwrap();
        assert_eq!(
            fs::read(&public_path).unwrap(),
            fs::read(direct_path).unwrap()
        );
        let loaded = OntologyEngine::load_pack(&public_path).unwrap();
        assert_eq!(loaded.pack().metadata(), engine.pack().metadata());
        assert_eq!(
            loaded
                .query("ASK { <urn:a> <urn:reach> <urn:c> }", View::Closure)
                .unwrap(),
            engine
                .query("ASK { <urn:a> <urn:reach> <urn:c> }", View::Closure)
                .unwrap()
        );
    }
}

#[test]
fn property_chain_lists_across_documents_retain_full_recursive_closure() {
    let root = tempdir().unwrap();
    let sources = [
        source(
            root.path(),
            "schema.ttl",
            "schema",
            "turtle",
            "<urn:ancestor> <http://www.w3.org/2002/07/owl#propertyChainAxiom> (<urn:ancestor> <urn:ancestor>) .",
        ),
        source(
            root.path(),
            "facts.nt",
            "facts",
            "ntriples",
            "<urn:a> <urn:ancestor> <urn:b> .\n<urn:b> <urn:ancestor> <urn:c> .\n<urn:c> <urn:ancestor> <urn:d> .",
        ),
    ];
    let (engine, stats) = OntologyEngine::build(&sources, "rdfs-property-chain-v1", &[]).unwrap();
    assert_eq!(stats.explicit_facts, 8);
    assert_eq!(stats.inferred_facts, 3);
    assert!(engine.pack().metadata().fixpoint_reached);
    let inferred: Value = serde_json::from_slice(
        &engine
            .query("ASK { <urn:a> <urn:ancestor> <urn:d> }", View::Inferred)
            .unwrap(),
    )
    .unwrap();
    assert_eq!(inferred["boolean"], true);
    let asserted: Value = serde_json::from_slice(
        &engine
            .query("ASK { <urn:a> <urn:ancestor> <urn:d> }", View::Asserted)
            .unwrap(),
    )
    .unwrap();
    assert_eq!(asserted["boolean"], false);
}

#[test]
fn invalid_sources_keep_first_source_error_and_existing_rule_admission() {
    let root = tempdir().unwrap();
    let mut first = source(
        root.path(),
        "first.nt",
        "first",
        "ntriples",
        "<urn:s> <urn:p> <urn:o> .",
    );
    first.expected_sha256 = "0".repeat(64);
    let second = source(root.path(), "second.nt", "second", "json", "{}");
    let error = match compile_sources(&[first, second]) {
        Ok(_) => panic!("invalid sources were accepted"),
        Err(error) => error.to_string(),
    };
    assert!(
        error.contains("RDF source SHA-256 mismatch: first"),
        "{error}"
    );
    let valid = source(
        root.path(),
        "valid.nt",
        "valid",
        "ntriples",
        "<urn:s> <urn:p> <urn:o> .",
    );
    let mut duplicate = valid.clone();
    duplicate.format = "json".into();
    let error = match compile_sources(&[valid.clone(), duplicate]) {
        Ok(_) => panic!("duplicate document ID was accepted"),
        Err(error) => error.to_string(),
    };
    assert!(
        error.contains("duplicate or empty source document ID"),
        "{error}"
    );
    assert!(compile_sources(&[]).is_err());
    assert!(OntologyEngine::build(&[valid], "no-rules-v1", &reach_rules()).is_err());
}

#[test]
fn prepared_projection_keeps_literal_direction_and_existing_literal_json() {
    let root = tempdir().unwrap();
    let sources = [source(
        root.path(),
        "literals.nt",
        "literals",
        "ntriples",
        "<urn:s> <urn:p> \"hello\"@en--ltr .\n\
         <urn:s> <urn:p> \"hello\"@en--rtl .\n\
         <urn:s> <urn:p> \"hello\"@en .\n\
         <urn:s> <urn:p> \"bonjour\"@fr .\n\
         <urn:s> <urn:p> \"01\"^^<http://www.w3.org/2001/XMLSchema#integer> .",
    )];
    let prepared = prepare_sources(&sources).unwrap();
    let projection = prepared
        .project(
            &SourceSelection {
                predicates: [("urn:p".into(), None)].into(),
                ..SourceSelection::default()
            },
            5,
        )
        .unwrap();
    let json = serde_json::to_value(&projection).unwrap();
    let literals = json["terms"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|term| term["kind"] == "literal")
        .cloned()
        .collect::<Vec<_>>();
    assert_eq!(
        literals,
        vec![
            json!({"kind":"literal","value":"01","language":null,
                "datatype":"http://www.w3.org/2001/XMLSchema#integer"}),
            json!({"kind":"literal","value":"bonjour","language":"fr",
                "datatype":"http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"}),
            json!({"kind":"literal","value":"hello","language":"en",
                "datatype":"http://www.w3.org/1999/02/22-rdf-syntax-ns#langString"}),
            json!({"kind":"literal","value":"hello","language":"en","direction":"ltr",
                "datatype":"http://www.w3.org/1999/02/22-rdf-syntax-ns#dirLangString"}),
            json!({"kind":"literal","value":"hello","language":"en","direction":"rtl",
                "datatype":"http://www.w3.org/1999/02/22-rdf-syntax-ns#dirLangString"}),
        ]
    );
    assert_eq!(projection.documents[0].metadata.len(), 5);
    let (direct, _) = OntologyEngine::build(&sources, "no-rules-v1", &[]).unwrap();
    fs::remove_file(&sources[0].path).unwrap();
    let (retained, _) = OntologyEngine::build_prepared(prepared, &[], "no-rules-v1", &[]).unwrap();
    assert!(retained.pack().term_id("\"hello\"@en--ltr").is_some());
    assert!(retained.pack().term_id("\"hello\"@en--rtl").is_some());
    let direct_path = root.path().join("direct.pack");
    let retained_path = root.path().join("retained.pack");
    direct.save_pack(&direct_path).unwrap();
    retained.save_pack(&retained_path).unwrap();
    assert_eq!(
        fs::read(direct_path).unwrap(),
        fs::read(retained_path).unwrap()
    );
}

#[test]
fn prepared_and_direct_agree_on_scopes_and_first_error() {
    let root = tempdir().unwrap();
    let docs = ["a", "b", "c"].map(|id| {
        source(
            root.path(),
            &format!("{id}.ttl"),
            id,
            "turtle",
            &format!("_:shared <urn:p> <urn:{id}> ."),
        )
    });
    let build = |more: &[Source]| {
        OntologyEngine::build_prepared(
            prepare_sources(&docs[..1]).unwrap(),
            more,
            "no-rules-v1",
            &[],
        )
    };
    let direct = |more: &[Source]| {
        let mut all = docs[..1].to_vec();
        all.extend_from_slice(more);
        OntologyEngine::build(&all, "no-rules-v1", &[])
    };
    let a = build(&docs[1..]).unwrap().0;
    let b = direct(&docs[1..]).unwrap().0;
    assert_eq!(a.pack().metadata(), b.pack().metadata());
    assert_eq!(a.pack().terms(), b.pack().terms());
    let rows = |e: &OntologyEngine| {
        e.pack()
            .statements()
            .map(|row| (row.quad, row.asserted, row.sources.to_vec()))
            .collect::<Vec<_>>()
    };
    assert_eq!(rows(&a), rows(&b));
    assert_eq!(
        rows(&a)
            .iter()
            .map(|r| r.0[1])
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        3
    );
    let mut bad = docs[1].clone();
    bad.expected_sha256 = "0".repeat(64);
    for (extra, error) in [
        (
            [bad.clone(), docs[0].clone()],
            "RDF source SHA-256 mismatch: b",
        ),
        (
            [docs[0].clone(), bad],
            "duplicate or empty source document ID",
        ),
    ] {
        let observed = build(&extra).err().unwrap().to_string();
        assert_eq!(observed, direct(&extra).err().unwrap().to_string());
        assert!(observed.contains(error), "{observed}");
    }
}

#[test]
fn checked_source_preparation_matches_frozen_pack_and_ordered_errors() {
    use ontokiln::engine::controlled::{self, Options, Status};
    use std::time::Duration;

    let root = tempdir().unwrap();
    let first = source(
        root.path(),
        "z.ttl",
        "first",
        "turtle",
        "_:b <urn:p> <relative> .\n<urn:s> <urn:p> <urn:o> .",
    );
    let second = source(
        root.path(),
        "a.nq",
        "second",
        "nquads",
        "_:b <urn:p> <urn:o> <urn:g> .\n<urn:s> <urn:p> <urn:o> .",
    );
    let sources = [first.clone(), second.clone()];
    let normal = compile_sources(&sources).unwrap();
    let checked = controlled::prepare_sources(&sources, &Options::default());
    assert_eq!(checked.status, Status::Complete);
    let checked = checked.prepared.unwrap().compile(&[]).unwrap();
    let normal_path = root.path().join("normal.pack");
    let checked_path = root.path().join("checked.pack");
    normal.save(&normal_path).unwrap();
    checked.save(&checked_path).unwrap();
    assert_eq!(
        fs::read(normal_path).unwrap(),
        fs::read(checked_path).unwrap()
    );

    let expired = Options {
        timeout: Some(Duration::ZERO),
        ..Options::default()
    };
    let stopped = controlled::prepare_sources(&sources, &expired);
    assert_eq!(stopped.status, Status::TimedOut);
    assert!(stopped.prepared.is_none() && stopped.error.is_none());
    expired.cancellation.cancel();
    let stopped = controlled::prepare_sources(&sources, &expired);
    assert_eq!(stopped.status, Status::Cancelled);
    assert!(stopped.prepared.is_none() && stopped.error.is_none());

    let mut bad_digest = first;
    bad_digest.expected_sha256 = "0".repeat(64);
    let mut missing = second;
    missing.path.set_extension("absent");
    let failed = controlled::prepare_sources(&[bad_digest, missing], &Options::default());
    assert_eq!(failed.status, Status::Failed);
    assert!(failed.prepared.is_none());
    assert_eq!(
        failed.error.as_deref(),
        Some("RDF source SHA-256 mismatch: first")
    );
}

#[test]
fn checked_build_keeps_closure_and_never_delivers_on_stop() {
    use ontokiln::engine::controlled::{self, Options, Status};
    use std::time::Duration;

    let root = tempdir().unwrap();
    let sources = [
        source(
            root.path(),
            "first.ttl",
            "first",
            "turtle",
            "<urn:a> <urn:edge> <urn:b> .",
        ),
        source(
            root.path(),
            "second.ttl",
            "second",
            "turtle",
            "<urn:b> <urn:edge> <urn:c> .",
        ),
    ];
    let rules = reach_rules();
    let (ordinary, stats) = OntologyEngine::build(&sources, "datalog-v1", &rules).unwrap();
    assert_eq!(stats.inferred_facts, 3);
    let complete = controlled::build(&sources, "datalog-v1", &rules, &Options::default());
    assert_eq!(complete.status, Status::Complete, "{:?}", complete.error);
    let (checked, checked_stats) = complete.built.unwrap();
    assert_eq!(checked_stats.inferred_facts, 3);
    let prepared = prepare_sources(&sources[..1]).unwrap();
    let complete = controlled::build_prepared(
        prepared,
        &sources[1..],
        "datalog-v1",
        &rules,
        &Options::default(),
    );
    assert_eq!(complete.status, Status::Complete, "{:?}", complete.error);
    let (extended, _) = complete.built.unwrap();
    let ordinary_file = root.path().join("ordinary.pack");
    ordinary.save_pack(&ordinary_file).unwrap();
    for (name, engine) in [("checked.pack", checked), ("extended.pack", extended)] {
        let path = root.path().join(name);
        engine.save_pack(&path).unwrap();
        assert_eq!(fs::read(&ordinary_file).unwrap(), fs::read(&path).unwrap());
    }

    let options = Options {
        timeout: Some(Duration::ZERO),
        ..Options::default()
    };
    let stopped = controlled::build(&sources, "datalog-v1", &rules, &options);
    assert_eq!(stopped.status, Status::TimedOut);
    assert!(stopped.built.is_none() && stopped.error.is_none());
    options.cancellation.cancel();
    let stopped = controlled::build_prepared(
        prepare_sources(&sources).unwrap(),
        &[],
        "datalog-v1",
        &rules,
        &options,
    );
    assert_eq!(stopped.status, Status::Cancelled);
    assert!(stopped.built.is_none() && stopped.error.is_none());
}
