use ontokiln::engine::OntologyEngine;
use ontokiln_compiler::v4::{Source, compile_sources};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};
use tempfile::tempdir;

fn source(root: &Path, rdf: &str) -> Source {
    fs::create_dir_all(root).unwrap();
    let path = root.join("data.ttl");
    fs::write(&path, rdf).unwrap();
    Source {
        path,
        document_id: "data.ttl".into(),
        format: "turtle".into(),
        expected_sha256: format!("{:x}", Sha256::digest(rdf.as_bytes())),
        base_iri: None,
    }
}

fn check_inherited_shape(embedded: bool) {
    use std::collections::BTreeSet;
    let root = tempdir().unwrap();
    for kind in ["NodeShape", "PropertyShape"] {
        let constraint = if kind == "NodeShape" {
            "sh:property <urn:Name> . <urn:Name> sh:path <urn:name>; sh:minCount 1 ."
        } else {
            "sh:path <urn:name>; sh:minCount 1 ."
        };
        let inherited = format!(
            "@prefix sh: <http://www.w3.org/ns/shacl#> .
             @prefix rdfs: <http://www.w3.org/2000/01/rdf-schema#> .
             <urn:Custom> rdfs:subClassOf <urn:Intermediate> .
             <urn:Intermediate> rdfs:subClassOf <urn:Custom>, sh:{kind} .
             <urn:Dog> a rdfs:Class, <urn:Custom>; {constraint}"
        );
        let direct = inherited.replace(
            "a rdfs:Class, <urn:Custom>",
            &format!("a rdfs:Class, sh:{kind}"),
        );
        let mut expected = None;
        for rdf in [&direct, &inherited] {
            let data = source(root.path(), "<urn:Fido> a <urn:Dog> .");
            let mut shapes = source(&root.path().join("shapes"), rdf);
            shapes.document_id = "shapes.ttl".into();
            let sources = if embedded {
                vec![data, shapes.clone()]
            } else {
                vec![data]
            };
            let (engine, _) = OntologyEngine::build(&sources, "no-rules-v1", &[]).unwrap();
            for selected in [None, Some(BTreeSet::from(["<urn:Dog>".into()]))] {
                let actual = if embedded {
                    engine.validate(None, selected.as_ref(), None, 32).unwrap()
                } else {
                    engine
                        .validate_shape_sources(
                            std::slice::from_ref(&shapes),
                            selected.as_ref(),
                            None,
                            32,
                        )
                        .unwrap()
                };
                assert_eq!(actual["conforms"], false, "{kind}, selected={selected:?}");
                assert_eq!(actual["checked_shapes"], 1);
                assert_eq!(actual["report"]["target_count"], 1);
                assert_eq!(actual["violations"], 1);
                assert_eq!(
                    actual["report"]["coverage"][0]["focus_nodes"],
                    serde_json::json!(["<urn:Fido>"])
                );
                if let Some(expected) = &expected {
                    assert_eq!(&actual, expected);
                } else {
                    expected = Some(actual);
                }
            }
        }
    }
}

#[test]
fn external_inherited_shapes_are_discovered_and_can_be_selected() {
    check_inherited_shape(false);
}

#[test]
fn embedded_inherited_shapes_are_discovered_and_can_be_selected() {
    check_inherited_shape(true);
}

#[test]
fn property_chain_list_lookup_deduplicates_edges_and_preserves_graph_scope() {
    use ontokiln_pack::v4::View;
    let root = tempdir().unwrap();
    let rdf = "@prefix owl: <http://www.w3.org/2002/07/owl#> .
        @prefix rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#> .
        <urn:chain> owl:propertyChainAxiom _:head .
        _:head rdf:first <urn:p>; rdf:rest rdf:nil .
        _:head rdf:first <urn:p> .
        <urn:s> <urn:p> <urn:o> .
        <urn:g> { _:head rdf:first <urn:other>; rdf:rest <urn:bad> . }";
    let mut input = source(root.path(), rdf);
    input.format = "trig".into();
    let (engine, stats) = OntologyEngine::build(&[input], "rdfs-property-chain-v1", &[]).unwrap();
    assert_eq!(stats.inferred_facts, 1);
    let answer: serde_json::Value = serde_json::from_slice(
        &engine
            .query("ASK { <urn:s> <urn:chain> <urn:o> }", View::Inferred)
            .unwrap(),
    )
    .unwrap();
    assert_eq!(answer["boolean"], true);
    let ambiguous = format!("{rdf}\n_:head rdf:first <urn:other> .");
    let mut input = source(root.path(), &ambiguous);
    input.format = "trig".into();
    let error = OntologyEngine::build(&[input], "rdfs-property-chain-v1", &[])
        .err()
        .unwrap()
        .to_string();
    assert!(
        error.contains("exactly one asserted RDF list edge"),
        "{error}"
    );
}

#[test]
fn implicit_class_targets_match_explicit_targets_including_subclasses() {
    let root = tempdir().unwrap();
    let data = source(
        root.path(),
        "<urn:Dog> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:Animal> . <urn:Fido> a <urn:Dog> .",
    );
    let (engine, _) = OntologyEngine::build(&[data], "no-rules-v1", &[]).unwrap();
    let implicit = "@prefix sh: <http://www.w3.org/ns/shacl#> . <urn:Animal> a sh:NodeShape, <http://www.w3.org/2000/01/rdf-schema#Class>; sh:property <urn:Name> . <urn:Name> sh:path <urn:name>; sh:minCount 1 .";
    let shape = source(&root.path().join("shapes"), implicit);
    let actual = engine
        .validate_shape_sources(&[shape], None, None, 32)
        .unwrap();
    assert_eq!(actual["conforms"], false);
    assert_eq!(actual["report"]["target_count"], 1);
    let explicit = implicit.replace("sh:property", "sh:targetClass <urn:Animal>; sh:property");
    let shape = source(&root.path().join("shapes"), &explicit);
    assert_eq!(
        actual,
        engine
            .validate_shape_sources(&[shape], None, None, 32)
            .unwrap()
    );
}

#[test]
fn derived_result_consumer_can_stop_before_collecting_all_rows() {
    let root = tempdir().unwrap();
    let pack = compile_sources(&[source(root.path(), "<urn:s> <urn:p> <urn:o> .")]).unwrap();
    let engine = ontokiln_reasoner::v4::EngineV4::new(pack);
    let query = spargebra::SparqlParser::new().parse_query("SELECT ?s ?p ?o WHERE { VALUES ?s { <urn:1> <urn:2> <urn:3> } BIND(<urn:p> AS ?p) BIND(<urn:o> AS ?o) }").unwrap();
    let mut consumed = 0;
    let result =
        engine.visit_bound_overlay(&query, ontokiln_pack::v4::View::Closure, &[], &[], |_| {
            consumed += 1;
            anyhow::ensure!(consumed <= 1, "BUDGET_EXHAUSTED");
            Ok(())
        });
    assert!(result.unwrap_err().to_string().contains("BUDGET_EXHAUSTED"));
    assert_eq!(consumed, 2);
}

#[test]
fn only_file_relative_sources_bind_the_effective_base_into_identity() {
    let root = tempdir().unwrap();
    for rdf in [
        "<#s> <urn:p> <urn:o> .",
        "<urn:s> <urn:p> <urn:o> .",
        "@base <https://example.test/> . <#s> <urn:p> <urn:o> .",
    ] {
        let first = compile_sources(&[source(&root.path().join("one"), rdf)]).unwrap();
        let second = compile_sources(&[source(&root.path().join("two"), rdf)]).unwrap();
        if rdf.starts_with("<#s>") {
            assert!(first.metadata().documents[0].base_iri.is_some());
            assert_ne!(
                first.metadata().source_tree_digest,
                second.metadata().source_tree_digest
            );
            assert_ne!(
                first.metadata().semantic_fingerprint,
                second.metadata().semantic_fingerprint
            );
        } else {
            assert!(first.metadata().documents[0].base_iri.is_none());
            assert_eq!(first.metadata(), second.metadata());
        }
    }
}

#[test]
fn direct_build_matches_the_two_pack_path_with_provenance_rules_and_graphs() {
    let root = tempdir().unwrap();
    let mut first = source(
        &root.path().join("one"),
        "@prefix owl: <http://www.w3.org/2002/07/owl#> . <urn:p2> owl:propertyChainAxiom (<urn:p> <urn:p>) . <urn:a> <urn:p> <urn:b> . <urn:b> <urn:p> <urn:c> .",
    );
    first.document_id = "one".into();
    let mut second = source(
        &root.path().join("two"),
        "<urn:a> <urn:p> <urn:b> . <urn:g> { _:same <urn:p> <urn:c> . }",
    );
    second.document_id = "two".into();
    second.format = "trig".into();
    let sources = [first, second];
    let rule = ontokiln_compiler::v4_materialize::Rule {
        rule_id: "generic-copy".into(),
        head: vec!["?s".into(), "<urn:copied>".into(), "?o".into()],
        body: vec![vec!["?s".into(), "<urn:p>".into(), "?o".into()]],
        filters: vec![],
    };
    for (index, profile) in ["no-rules-v1", "rdfs-supported-v1", "rdfs-property-chain-v1"]
        .into_iter()
        .enumerate()
    {
        let rules = if index == 0 {
            &[][..]
        } else {
            std::slice::from_ref(&rule)
        };
        let (legacy, expected) =
            ontokiln_compiler::materialize(compile_sources(&sources).unwrap(), profile, rules)
                .unwrap();
        let (direct, actual) = OntologyEngine::build(&sources, profile, rules).unwrap();
        assert_eq!(expected, actual);
        let a = root.path().join(format!("legacy-{index}.pack"));
        let b = root.path().join(format!("direct-{index}.pack"));
        legacy.save(&a).unwrap();
        direct.save_pack(&b).unwrap();
        assert_eq!(fs::read(a).unwrap(), fs::read(b).unwrap());
        let (prepared, stats) = ontokiln_compiler::v4::prepare_sources(&sources[..1])
            .unwrap()
            .build(&sources[1..], profile, rules)
            .unwrap();
        assert_eq!(stats, actual);
        assert_eq!(prepared.metadata(), direct.pack().metadata());
        assert_eq!(
            prepared.statements().collect::<Vec<_>>(),
            direct.pack().statements().collect::<Vec<_>>()
        );
    }
}

#[test]
fn legacy_no_rules_materialization_completes_unfinished_pack_metadata() {
    use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement, View};
    let pack = PackV4::from_statements(
        vec!["<urn:o>".into(), "<urn:p>".into(), "<urn:s>".into()],
        vec![Statement {
            quad: [DEFAULT_GRAPH, 2, 1, 0],
            asserted: true,
            sources: vec![],
        }],
        Metadata::new("raw", false),
    )
    .unwrap();
    let (pack, stats) = ontokiln_compiler::materialize(pack, "no-rules-v1", &[]).unwrap();
    assert_eq!(pack.metadata().profile_id, "no-rules-v1");
    assert!(pack.metadata().fixpoint_reached);
    let recipe = serde_json::to_vec(&(
        "no-rules-v1",
        Vec::<ontokiln_compiler::v4_materialize::Rule>::new(),
    ))
    .unwrap();
    assert_eq!(
        pack.metadata().semantic_fingerprint,
        format!("{:x}", Sha256::digest(recipe))
    );
    assert_eq!(stats.explicit_facts, 1);
    assert_eq!(stats.inferred_facts, 0);
    let engine = OntologyEngine::from_pack(pack).unwrap();
    let result: serde_json::Value = serde_json::from_slice(
        &engine
            .query("ASK { <urn:s> <urn:p> <urn:o> }", View::Closure)
            .unwrap(),
    )
    .unwrap();
    assert_eq!(result["boolean"], true);
}

#[test]
fn cached_shacl_keeps_external_shapes_and_concurrent_requests_isolated() {
    let root = tempdir().unwrap();
    let (engine, _) = OntologyEngine::build(
        &[source(root.path(), "<urn:s> <urn:p> <urn:o> .")],
        "no-rules-v1",
        &[],
    )
    .unwrap();
    let engine = std::sync::Arc::new(engine);
    let mut workers = Vec::new();
    for index in 0..8 {
        let predicate = if index % 2 == 0 {
            "urn:p"
        } else {
            "urn:absent"
        };
        let shapes = source(
            &root.path().join(format!("shapes-{index}")),
            &format!(
                "@prefix sh: <http://www.w3.org/ns/shacl#> . <urn:Shape> a sh:NodeShape; sh:targetNode <urn:s>; sh:property [sh:path <{predicate}>; sh:minCount 1] ."
            ),
        );
        let engine = std::sync::Arc::clone(&engine);
        workers.push(std::thread::spawn(move || {
            for _ in 0..8 {
                let result = engine
                    .validate_shape_sources(std::slice::from_ref(&shapes), None, None, 32)
                    .unwrap();
                assert_eq!(result["conforms"], index % 2 == 0);
                assert_eq!(result["report"]["target_count"], 1);
            }
        }));
    }
    for worker in workers {
        worker.join().unwrap();
    }
}

#[test]
fn derived_stream_preserves_direction_and_rejects_without_mutating_the_engine() {
    use ontokiln::engine::DerivedOptions;
    use ontokiln_pack::v4::View;
    use std::collections::BTreeMap;
    let root = tempdir().unwrap();
    let (engine, _) = OntologyEngine::build(
        &[source(root.path(), "<urn:s> <urn:p> <urn:o> .")],
        "no-rules-v1",
        &[],
    )
    .unwrap();
    let derived = ["SELECT ?s ?p ?o WHERE { VALUES (?s ?p ?o) { (<urn:new> <urn:p> \"hello\"@en--rtl) (<urn:new> <urn:p> \"hello\"@en--rtl) } }".into()];
    let query = "SELECT ?o WHERE { <urn:new> <urn:p> ?o }";
    let run = |rows| {
        engine.query_with_derived(
            query,
            View::Closure,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &[],
            DerivedOptions {
                queries: &derived,
                max_derived_facts: 1,
                max_intermediate_rows: rows,
            },
        )
    };
    assert!(run(1).unwrap_err().to_string().contains("BUDGET_EXHAUSTED"));
    let result: serde_json::Value = serde_json::from_slice(&run(2).unwrap()).unwrap();
    assert_eq!(result["results"]["bindings"].as_array().unwrap().len(), 1);
    assert_eq!(result["results"]["bindings"][0]["o"]["its:dir"], "rtl");
    let unchanged: serde_json::Value = serde_json::from_slice(
        &engine
            .query("ASK { <urn:new> ?p ?o }", View::Closure)
            .unwrap(),
    )
    .unwrap();
    assert_eq!(unchanged["boolean"], false);
}

#[test]
fn triple_terms_keep_blank_identity_within_a_document_and_apart_across_documents() {
    let root = tempdir().unwrap();
    let data = r#"
        _:n <urn:label> "shared" .
        <urn:s> <urn:says> <<( _:n <urn:p> <<( _:n <urn:q> _:n )>> )>> .
    "#;
    let first = source(&root.path().join("first"), data);
    let mut second = source(&root.path().join("second"), data);
    second.document_id = "second.ttl".into();
    let pack = compile_sources(&[first, second]).unwrap();
    assert_eq!(pack.quad_count(), 4, "{:?}", pack.terms());
    for doc in 0..2 {
        let blank = format!("_:f{doc}n0");
        let term = format!("<<( {blank} <urn:p> <<( {blank} <urn:q> {blank} )>> )>>");
        let expected: oxrdf::Term = term.parse().unwrap();
        let id = pack
            .term_id(&expected.to_string())
            .expect("scoped triple term");
        assert!(
            pack.statements()
                .any(|s| s.quad[3] == id && s.sources == [doc])
        );
    }
}

#[test]
fn triple_terms_are_objects_only_for_pack_and_rule_heads() {
    use ontokiln_compiler::v4_materialize::Rule;
    use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement};
    let triple = "<<( <urn:x> <urn:q> <urn:y> )>>"
        .parse::<oxrdf::Term>()
        .unwrap()
        .to_string();
    let terms = vec![triple.clone(), "<urn:p>".to_owned(), "<urn:s>".to_owned()];
    let pack = |quad| {
        PackV4::from_statements(
            terms.clone(),
            vec![Statement {
                quad,
                asserted: true,
                sources: vec![],
            }],
            Metadata::new("no-rules-v1", true),
        )
    };
    assert!(pack([DEFAULT_GRAPH, 2, 1, 0]).is_ok());
    assert!(pack([DEFAULT_GRAPH, 0, 1, 2]).is_err());
    assert!(pack([0, 2, 1, 0]).is_err());

    let root = tempdir().unwrap();
    let input = source(root.path(), &format!("<urn:s> <urn:p> {triple} ."));
    for (subject, predicate, reason) in [
        (
            triple.as_str(),
            "<urn:absent>",
            "subject/graph must be an IRI or blank node",
        ),
        ("?o", "<urn:p>", "derived quad has invalid RDF term kinds"),
    ] {
        let rule = Rule {
            rule_id: "invalid-head".into(),
            head: vec![subject.into(), "<urn:q>".into(), "<urn:s>".into()],
            body: vec![vec!["<urn:s>".into(), predicate.into(), "?o".into()]],
            filters: vec![],
        };
        let err = OntologyEngine::build(std::slice::from_ref(&input), "datalog-v1", &[rule])
            .err()
            .expect("illegal destination must not reach a live Pack");
        assert_eq!(err.to_string(), format!("RULE_INVALID: {reason}"));
    }
}

#[test]
fn decoder_rejects_a_triple_term_in_graph_or_subject_even_with_a_valid_checksum() {
    use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4};
    let root = tempdir().unwrap();
    let input = source(
        root.path(),
        "<urn:s> <urn:p> <<( <urn:x> <urn:q> <urn:y> )>> .",
    );
    let (engine, _) = OntologyEngine::build(&[input], "no-rules-v1", &[]).unwrap();
    let path = root.path().join("quoted.pack");
    engine.pack().save(&path).unwrap();
    let bytes = fs::read(path).unwrap();
    let [g, s, p, o] = PackV4::from_bytes(&bytes).unwrap().quad(0).unwrap();
    assert_eq!(g, DEFAULT_GRAPH);
    let encoded: Vec<_> = [g, s, p, o]
        .into_iter()
        .flat_map(u32::to_le_bytes)
        .collect();
    let row = bytes
        .windows(encoded.len())
        .position(|w| w == encoded)
        .unwrap();
    for offset in [row, row + 4] {
        let mut bad = bytes.clone();
        bad[offset..offset + 4].copy_from_slice(&o.to_le_bytes());
        let checksum = Sha256::digest(&bad[52..]);
        bad[20..52].copy_from_slice(&checksum);
        assert_eq!(
            PackV4::from_bytes(&bad).err().unwrap().to_string(),
            "invalid Pack v4 RDF quad"
        );
    }
}

#[test]
fn construct_reuses_bound_blank_nodes_and_allocates_template_nodes_per_solution() {
    use ontokiln::engine::DerivedOptions;
    use ontokiln_pack::v4::View;
    use std::collections::BTreeMap;
    let root = tempdir().unwrap();
    let (engine, _) = OntologyEngine::build(
        &[source(root.path(), "_:n <urn:p> <urn:a>, <urn:b> .")],
        "no-rules-v1",
        &[],
    )
    .unwrap();
    let derived = [
        "CONSTRUCT { ?s <urn:derived> _:link . _:link <urn:to> ?o } WHERE { ?s <urn:p> ?o }".into(),
        "CONSTRUCT { ?link <urn:copy> ?o } WHERE { ?link <urn:to> ?o }".into(),
    ];
    let bytes = engine.query_with_derived(
        "SELECT (COUNT(DISTINCT ?link) AS ?n) WHERE { ?s <urn:p> ?o ; <urn:derived> ?link . ?link <urn:to> ?o ; <urn:copy> ?o }",
        View::Closure, &BTreeMap::new(), &BTreeMap::new(), &[],
        DerivedOptions { queries: &derived, max_derived_facts: 6, max_intermediate_rows: 6 },
    ).unwrap();
    let rows: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(rows["results"]["bindings"][0]["n"]["value"], "2");
}

#[test]
fn hidden_bindings_cannot_supply_missing_derived_select_columns() {
    use ontokiln::engine::DerivedOptions;
    use ontokiln_pack::v4::View;
    use std::collections::BTreeMap;
    let root = tempdir().unwrap();
    let (engine, _) = OntologyEngine::build(
        &[source(root.path(), "<urn:s> <urn:p> <urn:o> .")],
        "no-rules-v1",
        &[],
    )
    .unwrap();
    let run = |projection: &str| {
        engine.query_with_derived(
            "SELECT ?s WHERE { ?s <urn:copy> ?o }",
            View::Closure,
            &BTreeMap::new(),
            &BTreeMap::from([("o".into(), "<urn:o>".into())]),
            &[],
            DerivedOptions {
                queries: &[format!(
                    "SELECT {projection} WHERE {{ ?s <urn:p> ?o . BIND(<urn:copy> AS ?p) }}"
                )],
                max_derived_facts: 1,
                max_intermediate_rows: 1,
            },
        )
    };
    assert!(run("?s ?p ?o").is_ok());
    assert!(
        run("?s ?p")
            .unwrap_err()
            .to_string()
            .contains("requires s, p and o")
    );
}
