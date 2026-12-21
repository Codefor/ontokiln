//! Pin goals separately from certificates, including false goals and corrupt steps.
use ontokiln::{
    artifact,
    engine::{
        OntologyEngine,
        explain::{Error, Explainer, Fact, Limits, Step},
    },
    identity,
};
use ontokiln_compiler::{Rule, Source};
use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4, Statement};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, path::Path, process::Command};
use tempfile::tempdir;

const GOAL: &str = include_str!("../examples/replay/field-goal.json");
const RULES: &str = include_str!("../examples/replay/field-rules.json");

fn source(file: &Path, format: &str) -> Source {
    Source {
        path: file.to_owned(),
        document_id: file.file_name().unwrap().to_str().unwrap().to_owned(),
        format: format.into(),
        expected_sha256: format!("{:x}", Sha256::digest(fs::read(file).unwrap())),
        base_iri: None,
    }
}

fn fields() -> (OntologyEngine, Vec<Rule>, Fact) {
    let root = Path::new("examples/scenarios/ontology");
    let sources = ["lineage.ttl", "vocabulary.ttl"].map(|f| source(&root.join(f), "turtle"));
    let rules: Vec<Rule> = serde_json::from_str(RULES).unwrap();
    let engine = OntologyEngine::build(&sources, "rdfs-supported-v1", &rules)
        .unwrap()
        .0;
    (engine, rules, serde_json::from_str(GOAL).unwrap())
}

#[test]
fn field_lineage_on_reloaded_pack_is_grounded_and_recipe_bound() {
    let (engine, mut rules, goal) = fields();
    let dir = tempdir().unwrap();
    let path = dir.path().join("f.pack");
    engine.save_pack(&path).unwrap();
    let saved = OntologyEngine::load_pack(&path).unwrap();
    let pack = saved.pack();
    let reader = Explainer::new(pack, &rules).unwrap();
    let proof = reader.explain(&goal, Limits::default()).unwrap();
    assert_eq!(proof.steps.len(), 11);
    let mut leaves = Vec::new();
    let mut applications = Vec::new();
    for step in &proof.steps {
        match step {
            Step::Asserted {
                document_id,
                sha256,
                ..
            } => {
                let bytes =
                    fs::read(Path::new("examples/scenarios/ontology").join(document_id)).unwrap();
                assert_eq!(sha256, &format!("{:x}", Sha256::digest(bytes)));
                leaves.push(document_id.as_str());
            }
            Step::Apply { rule, .. } => applications.push(rule.as_str()),
        }
    }
    leaves.sort_unstable();
    assert_eq!(
        leaves,
        [
            "lineage.ttl",
            "lineage.ttl",
            "lineage.ttl",
            "lineage.ttl",
            "vocabulary.ttl"
        ]
    );
    assert_eq!(
        applications,
        [
            "rdfs-v1:property",
            "rdfs-v1:property",
            "rdfs-v1:property",
            "field-direct",
            "field-upstream",
            "field-upstream"
        ]
    );
    assert_eq!(proof.steps.last().unwrap().fact(), &goal);
    assert_eq!(reader.verify(&goal, &proof, 11), Ok(()));
    assert_eq!(reader.verify(&goal, &proof, 10), Err(Error::Exhausted));
    assert_eq!(
        reader.explain(
            &goal,
            Limits {
                max_steps: 10,
                ..Limits::default()
            }
        ),
        Err(Error::Exhausted)
    );
    assert_eq!(
        reader.explain(
            &goal,
            Limits {
                max_visits: 0,
                ..Limits::default()
            }
        ),
        Err(Error::Exhausted)
    );
    let mut other = goal.clone();
    other.3 = "<urn:ontokiln:lab:Geo.debug>".into();
    assert_eq!(
        reader.explain(&other, Limits::default()),
        Err(Error::NotFound)
    );
    other.3 = "<urn:ontokiln:lab:Order.detail>".into();
    assert!(reader.explain(&other, Limits::default()).is_ok());
    assert_eq!(reader.verify(&other, &proof, 64), Err(Error::InvalidProof));
    assert_eq!(
        Explainer::new(pack, &[]).err(),
        Some(Error::SnapshotMismatch)
    );
    rules.reverse();
    assert_eq!(
        Explainer::new(pack, &rules).err(),
        Some(Error::SnapshotMismatch)
    );
    rules.reverse();
    rules[0].rule_id.push('2');
    assert_eq!(
        Explainer::new(pack, &rules).err(),
        Some(Error::SnapshotMismatch)
    );
}

#[test]
fn replay_rejects_untrusted_sources_bindings_and_disconnected_or_circular_steps() {
    let (engine, rules, goal) = fields();
    let reader = Explainer::new(engine.pack(), &rules).unwrap();
    let proof = reader.explain(&goal, Limits::default()).unwrap();
    let mut foreign = proof.clone();
    foreign.snapshot.source_tree_digest.clear();
    assert_eq!(
        reader.verify(&goal, &foreign, 64),
        Err(Error::SnapshotMismatch)
    );
    for (index, field, value) in [
        (0, "document_id", json!("lineage.ttl")),
        (0, "sha256", json!("0".repeat(64))),
        (2, "refs", json!([1, 0])),
        (2, "refs", json!([2, 1])),
        (2, "refs", json!([9, 1])),
        (10, "refs", json!([4, 9])),
        (10, "bindings", json!([])),
        (10, "rule", json!("field-direct")),
    ] {
        let mut changed = serde_json::to_value(&proof).unwrap();
        changed["steps"][index][field] = value;
        let bad = serde_json::from_value(changed).unwrap();
        assert_eq!(
            reader.verify(&goal, &bad, 64),
            Err(Error::InvalidProof),
            "{index} {field}"
        );
    }
    let mut bad = proof.clone();
    let last = bad.steps.pop().unwrap();
    let mut other = goal.clone();
    other.3 = "<urn:ontokiln:lab:Order.detail>".into();
    let extra = reader.explain(&other, Limits::default()).unwrap().steps[7].clone();
    bad.steps.extend([extra, last]);
    assert_eq!(reader.verify(&goal, &bad, 64), Err(Error::InvalidProof));
    let mut forged = proof.clone();
    let Step::Asserted {
        document_id,
        sha256,
        ..
    } = &proof.steps[0]
    else {
        panic!()
    };
    forged.steps = vec![Step::Asserted {
        fact: goal.clone(),
        document_id: document_id.clone(),
        sha256: sha256.clone(),
    }];
    assert_eq!(reader.verify(&goal, &forged, 64), Err(Error::InvalidProof));
}

#[test]
fn graph_identity_literal_lexemes_and_filters_are_checked_on_replay() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("data.nq");
    let lit = r#""01"^^<http://www.w3.org/2001/XMLSchema#integer>"#;
    fs::write(
        &path,
        format!("<urn:s> <urn:p> {lit} <urn:g> .\n<urn:s> <urn:p> \"value\"@en .\n"),
    )
    .unwrap();
    let rule = |op: &str| {
        serde_json::from_value::<Rule>(json!({
            "rule_id":op, "head":["?g","?s","<urn:q>","?o"],
            "body":[["?g","?s","<urn:p>","?o"]], "filters":[{"op":op,"var":"?o"}]
        }))
        .unwrap()
    };
    let rules = [rule("isIRI"), rule("isLiteral")];
    let (engine, _) =
        OntologyEngine::build(&[source(&path, "nquads")], "datalog-v1", &rules).unwrap();
    let reader = Explainer::new(engine.pack(), &rules).unwrap();
    let goal = Fact(
        Some("<urn:g>".into()),
        "<urn:s>".into(),
        "<urn:q>".into(),
        lit.into(),
    );
    let mut proof = reader
        .explain(
            &goal,
            Limits {
                max_steps: 2,
                max_visits: 2,
            },
        )
        .unwrap();
    assert_eq!(reader.verify(&goal, &proof, 2), Ok(()));
    let Step::Apply { rule, .. } = &mut proof.steps[1] else {
        panic!()
    };
    assert_eq!(rule, "isLiteral");
    *rule = "isIRI".into();
    assert_eq!(reader.verify(&goal, &proof, 2), Err(Error::InvalidProof));
    let mut other = goal.clone();
    other.3 = lit.replacen("01", "1", 1);
    assert_eq!(
        reader.explain(&other, Limits::default()),
        Err(Error::NotFound)
    );
    other = goal.clone();
    other.0 = None;
    assert_eq!(
        reader.explain(&other, Limits::default()),
        Err(Error::NotFound)
    );
    other.3 = "\"value\"@en".into();
    let proof = reader.explain(&other, Limits::default()).unwrap();
    assert_eq!(reader.verify(&other, &proof, 2), Ok(()));
    assert!(
        matches!(&proof.steps[1],Step::Apply{bindings,..} if bindings.contains(&("?g".into(),None)))
    );
    other.0 = Some("DEFAULT".into());
    assert_eq!(
        reader.explain(&other, Limits::default()),
        Err(Error::InvalidTarget)
    );
}

#[test]
fn cyclic_inferred_rows_in_a_structurally_valid_pack_cannot_ground_each_other() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("data.ttl");
    fs::write(&path, "<urn:s> <urn:unrelated> <urn:o> .").unwrap();
    let rules: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"p","head":["?s","<urn:p>","?o"],"body":[["?s","<urn:q>","?o"]]},
        {"rule_id":"q","head":["?s","<urn:q>","?o"],"body":[["?s","<urn:p>","?o"]]}
    ]))
    .unwrap();
    let (engine, _) =
        OntologyEngine::build(&[source(&path, "turtle")], "datalog-v1", &rules).unwrap();
    let pack = engine.pack();
    let goal = Fact(None, "<urn:s>".into(), "<urn:p>".into(), "<urn:o>".into());
    assert_eq!(
        Explainer::new(pack, &rules)
            .unwrap()
            .explain(&goal, Limits::default()),
        Err(Error::NotFound)
    );
    let mut rows: Vec<_> = pack.statements().collect();
    let id = |s: &str| pack.term_id(s).unwrap();
    for p in ["<urn:p>", "<urn:q>"] {
        rows.push(Statement {
            quad: [DEFAULT_GRAPH, id(&goal.1), id(p), id(&goal.3)],
            asserted: false,
            sources: vec![],
        });
    }
    let altered =
        PackV4::from_statements(pack.terms().to_owned(), rows, pack.metadata().clone()).unwrap();
    let reader = Explainer::new(&altered, &rules).unwrap();
    assert_eq!(
        reader.explain(&goal, Limits::default()),
        Err(Error::Unproven)
    );
}

#[test]
fn assertion_only_preserves_document_scoped_blank_nodes_and_rejects_source_drift() {
    let dir = tempdir().unwrap();
    let inputs = ["a.ttl", "b.ttl"].map(|file| {
        let path = dir.path().join(file);
        fs::write(&path, "_:x <urn:p> <urn:o> .").unwrap();
        source(&path, "turtle")
    });
    let pack = ontokiln_compiler::v4::compile_sources(&inputs).unwrap();
    let reader = Explainer::new(&pack, &[]).unwrap();
    let mut docs = Vec::new();
    for row in pack.statements() {
        let goal = Fact(
            None,
            pack.term(row.quad[1]).unwrap().into(),
            "<urn:p>".into(),
            "<urn:o>".into(),
        );
        let proof = reader
            .explain(
                &goal,
                Limits {
                    max_steps: 1,
                    max_visits: 0,
                },
            )
            .unwrap();
        assert_eq!(reader.verify(&goal, &proof, 1), Ok(()));
        let Step::Asserted { document_id, .. } = &proof.steps[0] else {
            panic!()
        };
        docs.push(document_id.clone());
    }
    docs.sort();
    assert_eq!(docs, ["a.ttl", "b.ttl"]);
    let mut meta = pack.metadata().clone();
    meta.documents[0].document_id = "replaced.ttl".into();
    let altered =
        PackV4::from_statements(pack.terms().to_owned(), pack.statements().collect(), meta)
            .unwrap();
    assert_eq!(
        Explainer::new(&altered, &[]).err(),
        Some(Error::SnapshotMismatch)
    );
}

#[test]
fn inspect_verifies_same_bytes_and_fails_without_partial_answers() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("delivery.pack");
    let manifest = dir.path().join("manifest.json");
    let saved = dir.path().join("proof.json");
    let output = Command::new(env!("CARGO_BIN_EXE_ontokiln"))
        .args(["build", "--sources", "examples/ontology", "--pack"])
        .arg(&path)
        .output()
        .unwrap();
    assert!(output.status.success(), "{:?}", output.stderr);
    let mut metadata =
        serde_json::to_value(artifact::describe_pack(&path, &identity::kernel()).unwrap()).unwrap();
    fs::write(&manifest, serde_json::to_vec(&metadata).unwrap()).unwrap();
    let cli = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_ontokiln"))
            .args(["inspect", "--pack"])
            .arg(&path)
            .args(args)
            .output()
            .unwrap()
    };
    let old: Value = serde_json::from_slice(&cli(&[]).stdout).unwrap();
    assert_eq!(old["metadata"], metadata["metadata"]);
    let cmd = |args: &[&str]| {
        let mut flags = vec!["--explain", "examples/replay/type-goal.json"];
        flags.extend(args);
        cli(&flags)
    };
    let result = cmd(&["--manifest", manifest.to_str().unwrap()]);
    assert!(result.status.success(), "{:?}", result.stderr);
    assert_eq!(result.stdout, cmd(&[]).stdout);
    let mut evidence: Value = serde_json::from_slice(&result.stdout).unwrap();
    assert_eq!(evidence["proof"]["steps"].as_array().unwrap().len(), 5);
    assert_eq!(evidence["pack_sha256"], metadata["pack"]["sha256"]);
    fs::write(&saved, result.stdout).unwrap();
    let verify = ["--verify", saved.to_str().unwrap()];
    let receipt: Value = serde_json::from_slice(&cmd(&verify).stdout).unwrap();
    assert_eq!(receipt["status"], "verified");
    let failed = |out: std::process::Output, code: &str| {
        assert!(!out.status.success() && out.stdout.is_empty());
        let msg = String::from_utf8_lossy(&out.stderr);
        assert!(msg.contains(code), "{msg}");
    };
    failed(cli(&verify), "--explain");
    failed(cmd(&["--max-steps", "4"]), "exhausted");
    failed(cmd(&["--max-visits", "0"]), "exhausted");
    failed(
        cmd(&["--verify", verify[1], "--max-visits", "5"]),
        "--max-visits",
    );
    evidence["pack_sha256"] = json!("0".repeat(64));
    fs::write(&saved, serde_json::to_vec(&evidence).unwrap()).unwrap();
    failed(cmd(&verify), "snapshot-mismatch");
    metadata["pack"]["bytes"] = json!(1);
    fs::write(&manifest, serde_json::to_vec(&metadata).unwrap()).unwrap();
    failed(
        cmd(&["--manifest", manifest.to_str().unwrap()]),
        "PACK_MANIFEST_MISMATCH",
    );
    fs::File::create(&saved)
        .unwrap()
        .set_len(16 * 1024 * 1024 + 1)
        .unwrap();
    failed(cmd(&verify), "exhausted");
}

#[test]
fn selective_join_preserves_rule_order_and_charges_only_returned_rows() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("fan.nt");
    let goal = Fact(None, "<urn:a>".into(), "<urn:r>".into(), "<urn:z>".into());
    let first = ["?a", "<urn:p>", "?m"];
    let second = ["?m", "<urn:q>", "?z"];
    // The unique witness is last on the wide side. Exercise both ends and
    // both declaration orders so reversing every join cannot pass.
    for wide_left in [true, false] {
        let mut data = String::from("<urn:a> <urn:p> <urn:w> .\n<urn:w> <urn:q> <urn:z> .\n");
        for i in 0..128 {
            if wide_left {
                data.push_str(&format!("<urn:a> <urn:p> <urn:d{i}> .\n"));
            } else {
                data.push_str(&format!("<urn:d{i}> <urn:q> <urn:z> .\n"));
            }
        }
        fs::write(&path, data).unwrap();
        for body in [[first, second], [second, first]] {
            let rules: Vec<Rule> = serde_json::from_value(json!([{
                "rule_id":"link", "head":["?a","<urn:r>","?z"], "body":body
            }]))
            .unwrap();
            let (engine, _) =
                OntologyEngine::build(&[source(&path, "ntriples")], "datalog-v1", &rules).unwrap();
            let reader = Explainer::new(engine.pack(), &rules).unwrap();
            let limited = |max_visits| {
                reader.explain(
                    &goal,
                    Limits {
                        max_steps: 3,
                        max_visits,
                    },
                )
            };
            assert_eq!(limited(1), Err(Error::Exhausted));
            let mut proof = limited(2).unwrap();
            assert_eq!(reader.explain(&goal, Limits::default()).unwrap(), proof);
            assert_eq!(reader.verify(&goal, &proof, 3), Ok(()));
            for (i, atom) in body.iter().enumerate() {
                assert_eq!(proof.steps[i].fact().2, atom[1]);
            }
            let Step::Apply { refs, .. } = &mut proof.steps[2] else {
                panic!()
            };
            refs.swap(0, 1);
            assert_eq!(reader.verify(&goal, &proof, 3), Err(Error::InvalidProof));
        }
    }
}

#[test]
fn selective_join_replans_after_binding_and_undoes_failed_candidates() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("joins.nq");
    // Scan q backwards, then p with a bound object. The first q candidate
    // binds a wrong value on p. It must unwind before trying the second.
    let mut data = String::from(
        "<urn:a> <urn:p> <urn:k1> <urn:g> .\n\
         <urn:w> <urn:p> <urn:k2> <urn:g> .\n\
         <urn:k1> <urn:q> <urn:z> <urn:g> .\n\
         <urn:k2> <urn:q> <urn:z> <urn:g> .\n\
         <urn:s> <urn:first> <urn:w> <urn:g> .\n\
         <urn:s> <urn:first> <urn:a> .\n",
    );
    for i in 0..8 {
        data.push_str(&format!("<urn:s> <urn:first> <urn:d{i}> <urn:g> .\n"));
        data.push_str(&format!("<urn:d{i}> <urn:p> <urn:other> <urn:g> .\n"));
    }
    fs::write(&path, data).unwrap();
    let rules: Vec<Rule> = serde_json::from_value(json!([{
        "rule_id":"path", "head":["?g","?s","<urn:r>","?z"],
        "body":[["?g","?s","<urn:first>","?a"],["?g","?a","<urn:p>","?b"],
                ["?g","?b","<urn:q>","?z"]]
    }]))
    .unwrap();
    let (engine, _) =
        OntologyEngine::build(&[source(&path, "nquads")], "datalog-v1", &rules).unwrap();
    let goal = Fact(
        Some("<urn:g>".into()),
        "<urn:s>".into(),
        "<urn:r>".into(),
        "<urn:z>".into(),
    );
    let reader = Explainer::new(engine.pack(), &rules).unwrap();
    let limited = |max_visits| {
        reader.explain(
            &goal,
            Limits {
                max_steps: 4,
                max_visits,
            },
        )
    };
    assert_eq!(limited(4), Err(Error::Exhausted));
    let proof = limited(5).unwrap();
    assert_eq!(proof.steps[0].fact().3, "<urn:w>");
    assert_eq!(proof.steps[1].fact().3, "<urn:k2>");
    assert_eq!(proof.steps[2].fact().1, "<urn:k2>");
    assert_eq!(reader.verify(&goal, &proof, 4), Ok(()));
}

#[test]
fn replay_rejects_a_valid_but_unused_assertion() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("facts.ttl");
    fs::write(
        &path,
        "<urn:a> <urn:p> <urn:o> .\n<urn:b> <urn:p> <urn:o> .",
    )
    .unwrap();
    let pack = ontokiln_compiler::v4::compile_sources(&[source(&path, "turtle")]).unwrap();
    let reader = Explainer::new(&pack, &[]).unwrap();
    let fact = |s: &str| Fact(None, s.into(), "<urn:p>".into(), "<urn:o>".into());
    let first = fact("<urn:a>");
    let target = fact("<urn:b>");
    let mut proof = reader.explain(&first, Limits::default()).unwrap();
    let goal = reader.explain(&target, Limits::default()).unwrap();
    assert_eq!(reader.verify(&first, &proof, 1), Ok(()));
    assert_eq!(reader.verify(&target, &goal, 1), Ok(()));
    proof.steps.extend(goal.steps);
    // Each row is valid, unique and independently grounded. Only connectivity fails.
    assert_eq!(reader.verify(&target, &proof, 2), Err(Error::InvalidProof));
}
