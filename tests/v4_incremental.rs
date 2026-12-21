//! The full builder is a differential oracle. Ground facts, provenance,
//! retraction, delta counts and error expectations are independent.
use anyhow::Result;
use ontokiln::{
    artifact,
    delivery::{self, RebuildMode as Mode, RebuildReport},
    engine::OntologyEngine as Engine,
    identity,
};
use ontokiln_compiler::{Rule, Source};
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, path::Path, process::Command};
use tempfile::tempdir;

const D: &str = "datalog-v1";
const R: &str = "rdfs-supported-v1";
const A: &str = "<urn:a> <urn:p> <urn:b> .";
const B: &str = "<urn:b> <urn:p> <urn:c> .";
const C: &str = "<urn:c> <urn:p> <urn:d> .";

fn source(dir: &Path, name: &str, data: &str) -> Source {
    let path = dir.join(name);
    fs::write(&path, data).unwrap();
    Source {
        path,
        format: if name.ends_with(".trig") {
            "trig"
        } else {
            "turtle"
        }
        .into(),
        document_id: name.into(),
        expected_sha256: format!("{:x}", Sha256::digest(data.as_bytes())),
        base_iri: None,
    }
}

fn rules() -> Vec<Rule> {
    serde_json::from_value(json!([
        {"rule_id":"copy","head":["?x","<urn:q>","?y"],"body":[["?x","<urn:p>","?y"]]},
        {"rule_id":"extend","head":["?x","<urn:q>","?z"],
            "body":[["?x","<urn:q>","?y"],["?y","<urn:p>","?z"]]},
        {"rule_id":"other","head":["?x","<urn:v>","?y"],"body":[["?x","<urn:u>","?y"]]}
    ]))
    .unwrap()
}

fn check(
    base: &Engine,
    inputs: &[Source],
    profile: &str,
    rules: &[Rule],
) -> Result<(Engine, RebuildReport)> {
    let (next, stats, report) = delivery::rebuild(base, inputs, profile, rules)?;
    let (full, independent) = Engine::build(inputs, profile, rules)?;
    assert_eq!(stats.explicit_facts, independent.explicit_facts);
    assert_eq!(stats.inferred_facts, independent.inferred_facts);
    let dir = tempdir()?;
    let (a, b) = (dir.path().join("inc"), dir.path().join("full"));
    next.save_pack(&a)?;
    full.save_pack(&b)?;
    assert_eq!(fs::read(a)?, fs::read(b)?);
    Ok((next, report))
}

fn ask(e: &Engine, triple: &str, view: View) -> bool {
    let bytes = e.query(&format!("ASK {{ {triple} }}"), view).unwrap();
    serde_json::from_slice::<Value>(&bytes).unwrap()["boolean"]
        .as_bool()
        .unwrap()
}

#[test]
fn bridge_joins_old_inferences_in_both_directions_and_promotion_changes_provenance() -> Result<()> {
    let dir = tempdir()?;
    let mut docs = vec![
        source(dir.path(), "a.ttl", A),
        source(dir.path(), "c.ttl", C),
    ];
    let rules = rules();
    let (old, _) = Engine::build(&docs, D, &rules)?;
    let (_, stats, same) = delivery::rebuild(&old, &docs, D, &rules)?;
    assert_eq!(same.mode, Mode::UnchangedClosure);
    assert_eq!(
        (stats.fixpoint_iterations, stats.executed_rule_evaluations),
        (0, 0)
    );
    assert_eq!(same.retained_inferred, 2);
    docs.push(source(dir.path(), "b.ttl", &format!("{B} {B} {A}")));
    let (next, report) = check(&old, &docs, D, &rules)?;
    assert_eq!(report.mode, Mode::Insertions);
    assert_eq!((report.initial_delta, report.retained_inferred), (1, 2));
    assert_eq!((report.reused_documents, report.parsed_documents), (2, 1));
    let goal = "<urn:a> <urn:q> <urn:d>";
    assert!(ask(&next, goal, View::Inferred));
    assert!(!ask(&old, goal, View::Closure));
    assert_eq!(next.pack().quad_count(), 9);
    assert!(next.pack().statements().any(|s| s.sources == [0, 2]));
    docs.push(source(dir.path(), "d.ttl", &format!("{goal} .")));
    let (promoted, report) = check(&next, &docs, D, &rules)?;
    assert_eq!(report.mode, Mode::UnchangedClosure);
    assert_eq!(report.retained_inferred, 5);
    assert!(ask(&promoted, goal, View::Asserted));
    assert!(!ask(&promoted, goal, View::Inferred));
    docs.pop();
    let (back, report) = check(&promoted, &docs, D, &rules)?;
    assert_eq!(report.mode, Mode::PartialRederivation);
    assert!(ask(&back, goal, View::Inferred));
    Ok(())
}

#[test]
fn retraction_cannot_support_itself_or_discard_disjoint_proofs() -> Result<()> {
    let dir = tempdir()?;
    let mut rules = rules();
    rules.push(serde_json::from_value(json!({"rule_id":"cycle",
        "head":["?x","<urn:p>","?y"],"body":[["?x","<urn:q>","?y"]]}))?);
    let mut docs = vec![
        source(dir.path(), "u.ttl", "<urn:a> <urn:u> <urn:b> ."),
        source(dir.path(), "a.ttl", A),
        source(dir.path(), "a2.ttl", A),
    ];
    let (old, _) = Engine::build(&docs, D, &rules)?;
    docs.pop();
    let (one, report) = check(&old, &docs, D, &rules)?;
    assert_eq!(report.mode, Mode::UnchangedClosure);
    assert!(ask(&one, A, View::Asserted));
    docs.pop();
    let (last, report) = check(&one, &docs, D, &rules)?;
    assert_eq!(report.mode, Mode::PartialRederivation);
    assert_eq!((report.rederived_rules, report.retained_inferred), (3, 1));
    assert_eq!(last.pack().quad_count(), 2);
    assert!(!ask(&last, A, View::Closure));
    assert!(!ask(&last, "<urn:a> <urn:q> <urn:b>", View::Closure));
    assert!(ask(&last, "<urn:a> <urn:v> <urn:b>", View::Inferred));
    Ok(())
}

#[test]
fn physical_graph_drop_never_becomes_default_and_scoped_blanks_survive_reordering() -> Result<()> {
    let dir = tempdir()?;
    let left = source(
        dir.path(),
        "a.trig",
        r#"<urn:g> { <urn:a> <urn:p> <urn:b> . }
        _:g { _:s <urn:name> "déjà"@fr . }"#,
    );
    let right = source(
        dir.path(),
        "b.trig",
        r#"_:g { _:s <urn:name> "0007"^^<http://www.w3.org/2001/XMLSchema#integer> . }"#,
    );
    let empty = source(dir.path(), "empty.ttl", "");
    let mut docs = vec![left, right, empty];
    let (base, _) = Engine::build(&docs, R, &[])?;
    let (reused, r) = check(&base, &docs, R, &[])?;
    assert_eq!(r.reused_documents, 3);
    docs[0] = source(dir.path(), "a.trig", A);
    let (removed, r) = check(&reused, &docs, R, &[])?;
    assert_eq!(r.mode, Mode::FullAfterRemoval);
    assert_eq!(removed.pack().term_id("<urn:g>"), None);
    docs.swap(0, 1);
    let (_, r) = check(&removed, &docs, "no-rules-v1", &[])?;
    assert_eq!(r.mode, Mode::AssertionsOnly);
    assert_eq!((r.reused_documents, r.parsed_documents), (1, 2));
    Ok(())
}

#[test]
fn fingerprints_cover_rule_edits_profiles_and_generated_chain_programs() -> Result<()> {
    let dir = tempdir()?;
    let inputs = [source(dir.path(), "a.ttl", A)];
    let mut rules = rules();
    let (old, _) = Engine::build(&inputs, D, &rules)?;
    rules[0].head[1] = "<urn:new>".into();
    let (next, r) = check(&old, &inputs, D, &rules)?;
    assert_eq!(r.mode, Mode::FullAfterRecipeChange);
    assert_eq!(r.reused_documents, 1);
    assert!(!ask(&next, "<urn:a> <urn:q> <urn:b>", View::Closure));
    assert!(ask(&next, "<urn:a> <urn:new> <urn:b>", View::Inferred));
    let (_, r) = check(&next, &inputs, R, &[])?;
    assert_eq!(r.mode, Mode::FullAfterRecipeChange);
    let profile = "rdfs-property-chain-v1";
    let mut docs = vec![source(dir.path(), "facts.ttl", &format!("{A} {B}"))];
    let (old, _) = Engine::build(&docs, profile, &[])?;
    docs.push(source(
        dir.path(),
        "chain.ttl",
        "<urn:t> <http://www.w3.org/2002/07/owl#propertyChainAxiom> (<urn:p> <urn:p>) .",
    ));
    let (after, r) = check(&old, &docs, profile, &[])?;
    assert_eq!(r.mode, Mode::FullAfterRecipeChange);
    assert!(ask(&after, "<urn:a> <urn:t> <urn:c>", View::Inferred));
    docs.pop();
    let (back, _) = check(&after, &docs, profile, &[])?;
    assert!(!ask(&back, "<urn:a> <urn:t> <urn:c>", View::Closure));
    Ok(())
}

#[test]
fn error_paths_and_relative_iris_do_not_trust_an_apparent_hit() -> Result<()> {
    let dir = tempdir()?;
    let base_doc = source(dir.path(), "stable.ttl", A);
    let inputs = std::slice::from_ref(&base_doc);
    let reverse: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"reverse","head":["?y","<urn:q>","?x"],"body":[["?x","<urn:p>","?y"]]}
    ]))?;
    let (base, _) = Engine::build(inputs, D, &reverse)?;
    let bad = source(dir.path(), "literal.ttl", r#"<urn:b> <urn:p> "bad" ."#);
    let invalid = [base_doc.clone(), bad];
    for failure in [
        delivery::rebuild(&base, &invalid, D, &reverse).err(),
        Engine::build(&invalid, D, &reverse).err(),
    ] {
        assert!(
            failure
                .unwrap()
                .to_string()
                .contains("invalid RDF term kinds")
        );
    }
    assert!(delivery::rebuild(&base, &[], D, &reverse).is_err());
    assert!(delivery::rebuild(&base, &[base_doc.clone(), base_doc.clone()], D, &reverse).is_err());
    fs::write(&base_doc.path, B)?;
    assert!(
        delivery::rebuild(&base, inputs, D, &reverse)
            .err()
            .unwrap()
            .to_string()
            .contains("SHA-256 mismatch")
    );
    assert!(ask(&base, A, View::Asserted));
    let other = tempdir()?;
    let relative = "<relative> <urn:q> <urn:x> .";
    let first = source(dir.path(), "doc.ttl", relative);
    let (old, _) = Engine::build(&[first], D, &[])?;
    let moved = [source(other.path(), "doc.ttl", relative)];
    let (new, r) = check(&old, &moved, D, &[])?;
    assert_eq!(r.parsed_documents, 1);
    assert_ne!(old.pack().terms(), new.pack().terms());
    assert!(delivery::verify_rebuild(&old, &moved, D, &[]).is_err());
    Ok(())
}

#[test]
fn cli_checks_manifest_before_reuse_and_full_build_before_publication() -> Result<()> {
    let dir = tempdir()?;
    let root = dir.path();
    let data = root.join("input");
    fs::create_dir(&data)?;
    let doc = source(&data, "base.ttl", A);
    let (base, _) = Engine::build(&[doc], D, &rules())?;
    let prev = root.join("old.pack");
    base.save_pack(&prev)?;
    let before = fs::read(&prev)?;
    let manifest = root.join("manifest.json");
    let descriptor = artifact::describe_pack(&prev, &identity::kernel())?;
    let rules_file = root.join("rules.json");
    fs::write(&rules_file, serde_json::to_vec(&rules())?)?;
    source(&data, "more.ttl", B);
    let next = root.join("next.pack");
    let mut build = Command::new(env!("CARGO_BIN_EXE_ontokiln"));
    build
        .args(["build", "--profile", D, "--previous-pack"])
        .arg(&prev)
        .arg("--previous-manifest")
        .arg(&manifest)
        .arg("--sources")
        .arg(&data)
        .arg("--pack")
        .arg(&next)
        .arg("--rules")
        .arg(&rules_file)
        .args(["--verify-full", "--analyze", "--include-recipe"]);
    let mut bad = serde_json::to_value(&descriptor)?;
    bad["pack"]["sha256"] = json!("0".repeat(64));
    fs::write(&manifest, serde_json::to_vec(&bad)?)?;
    let refused = build.output()?;
    assert!(!refused.status.success() && refused.stdout.is_empty() && !next.exists());
    fs::write(&manifest, serde_json::to_vec(&descriptor)?)?;
    let ok = build.output()?;
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );
    let response: Value = serde_json::from_slice(&ok.stdout)?;
    assert_eq!(response["incremental"]["mode"], "insertions");
    assert_eq!(response["incremental"]["verified_full"], true);
    assert_eq!(response["inferred_facts"], 3);
    let report: Value = serde_json::from_slice(&ok.stderr)?;
    let phases: Vec<_> = report["phases"]
        .as_array()
        .unwrap()
        .iter()
        .map(|p| &p["phase"])
        .collect();
    assert_eq!(
        phases,
        [
            "load_previous",
            "prepare",
            "normalize",
            "materialize",
            "pack",
            "initialize",
            "verify_full",
            "save"
        ]
    );
    let engine = Engine::load_pack(&next)?;
    let recipe: delivery::Recipe = serde_json::from_value(response["recipe"].clone())?;
    recipe.explainer(engine.pack())?;
    assert!(ask(&engine, "<urn:a> <urn:q> <urn:c>", View::Inferred));
    assert!(!build.output()?.status.success());
    assert_eq!(fs::read(prev)?, before);
    Ok(())
}

#[test]
fn every_transition_among_small_cyclic_graphs_matches_a_fresh_pack() -> Result<()> {
    let dir = tempdir()?;
    let edges = [
        A,
        B,
        "<urn:c> <urn:p> <urn:a> .",
        "<urn:a> <urn:q> <urn:b> .",
        "<urn:b> <urn:u> <urn:c> .",
    ];
    let rules = rules();
    let snapshots: Vec<_> = (0..32)
        .map(|mask| {
            let text = edges
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, s)| *s)
                .collect::<Vec<_>>()
                .join("\n");
            let mut doc = source(dir.path(), &format!("{mask}.ttl"), &text);
            doc.document_id = "graph".into();
            let (fresh, _) = Engine::build(std::slice::from_ref(&doc), D, &rules).unwrap();
            (doc, fresh)
        })
        .collect();
    for (_, old) in &snapshots {
        for (doc, fresh) in &snapshots {
            let (next, _, _) = delivery::rebuild(old, std::slice::from_ref(doc), D, &rules)?;
            assert_eq!(next.pack().metadata(), fresh.pack().metadata());
            assert_eq!(next.pack().terms(), fresh.pack().terms());
            assert!(next.pack().statements().eq(fresh.pack().statements()));
        }
    }
    Ok(())
}

#[test]
fn sparse_seeds_and_rdfs_retractions_reach_the_read_and_validation_views() -> Result<()> {
    let dir = tempdir()?;
    let mut docs = vec![source(dir.path(), "a.ttl", A)];
    let (base, _) = Engine::build(&docs, D, &rules())?;
    docs.push(source(
        dir.path(),
        "dormant.ttl",
        "<urn:e> <urn:unused> 1,2,3,4,5 .",
    ));
    let (next, stats, _) = delivery::rebuild(&base, &docs, D, &rules())?;
    assert_eq!(stats.fixpoint_iterations, 0);
    assert_eq!(next.pack().quad_count(), 7);
    docs.push(source(dir.path(), "more.ttl", B));
    let (appended, _) = check(&next, &docs, D, &rules())?;
    assert!(ask(&appended, "<urn:a> <urn:q> <urn:c>", View::Inferred));
    let shapes = [source(
        dir.path(),
        "shapes.ttl",
        "@prefix sh:<http://www.w3.org/ns/shacl#> .
        <urn:S> a sh:NodeShape ; sh:targetNode <urn:a> ; sh:class <urn:T> .",
    )];
    let (old, _) = Engine::build(&docs, R, &[])?;
    let violations = |engine: &Engine| -> Result<Value> {
        Ok(engine.validate_shape_sources(&shapes, None, None, 32)?["violations"].clone())
    };
    assert_eq!(violations(&old)?, 1);
    docs.push(source(
        dir.path(),
        "schema.ttl",
        "<urn:p> <http://www.w3.org/2000/01/rdf-schema#domain> <urn:T> .",
    ));
    let (typed, _) = check(&old, &docs, R, &[])?;
    assert_eq!(violations(&typed)?, 0);
    docs.pop();
    let (retracted, report) = check(&typed, &docs, R, &[])?;
    assert_eq!(report.mode, Mode::FullAfterRemoval);
    assert_eq!(violations(&retracted)?, 1);
    assert_eq!(violations(&typed)?, 0);
    Ok(())
}

// AP15: construct a structurally valid but stale candidate. Do not use the
// incremental builder as the oracle for any of the changed observations.
#[test]
fn full_verification_compares_every_field_and_the_last_source() -> Result<()> {
    use ontokiln_pack::v4::PackV4;
    let dir = tempdir()?;
    let docs = [
        source(dir.path(), "a.ttl", &format!("{A}\n{B}")),
        source(dir.path(), "b.ttl", A),
    ];
    let (full, _) = Engine::build(&docs, D, &[])?;
    delivery::verify_rebuild(&full, &docs, D, &[])?;
    let pack = full.pack();
    let rows = pack.statements().collect::<Vec<_>>();
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0].sources, [0, 1]);
    assert_eq!(rows[1].sources, [0]);
    let reject = |candidate| -> Result<()> {
        let candidate = Engine::from_pack(candidate)?;
        assert!(delivery::verify_rebuild(&candidate, &docs, D, &[]).is_err());
        Ok(())
    };
    let terms = pack.terms().to_vec();
    let meta = pack.metadata().clone();
    let mut wrong = meta.clone();
    wrong.documents[1].base_iri = Some("urn:other".into());
    reject(PackV4::from_statements(terms.clone(), rows.clone(), wrong)?)?;
    let mut words = terms.clone();
    let id = pack.term_id("<urn:c>").unwrap() as usize;
    words[id] = "<urn:d>".into();
    reject(PackV4::from_statements(words, rows.clone(), meta.clone())?)?;
    reject(PackV4::from_statements(
        terms.clone(),
        rows[..1].to_vec(),
        meta.clone(),
    )?)?;
    let mut changed = rows.clone();
    changed[1].quad[3] = rows[0].quad[3];
    reject(PackV4::from_statements(
        terms.clone(),
        changed,
        meta.clone(),
    )?)?;
    let mut stale = rows;
    stale[1].sources = vec![1];
    reject(PackV4::from_statements(terms, stale, meta)?)?;

    // The bit can be changed independently on a row with no origins.
    let (with_inference, _) = Engine::build(&docs, D, &rules())?;
    let p = with_inference.pack();
    let mut statements = p.statements().collect::<Vec<_>>();
    let inferred = statements.iter_mut().find(|s| !s.asserted).unwrap();
    assert!(inferred.sources.is_empty());
    inferred.asserted = true;
    let candidate = Engine::from_pack(PackV4::from_statements(
        p.terms().to_vec(),
        statements,
        p.metadata().clone(),
    )?)?;
    assert!(delivery::verify_rebuild(&candidate, &docs, D, &rules()).is_err());

    // A failed fresh build must not become an empty answer or reuse the old image.
    fs::write(&docs[0].path, C)?;
    assert!(delivery::verify_rebuild(&full, &docs, D, &[]).is_err());
    Ok(())
}

#[test]
fn failed_full_verification_never_saves_the_candidate() -> Result<()> {
    use ontokiln_pack::v4::PackV4;
    let dir = tempdir()?;
    let data = dir.path().join("input");
    fs::create_dir(&data)?;
    let docs = [
        source(&data, "a.ttl", &format!("{A}\n{B}")),
        source(&data, "b.ttl", A),
    ];
    let (full, _) = Engine::build(&docs, D, &[])?;
    let p = full.pack();
    // Fault injection: a trusted-producer assumption is deliberately broken.
    // The old bytes still pass structural validation, with one stale origin.
    let mut rows = p.statements().collect::<Vec<_>>();
    assert_eq!(rows[1].sources, [0]);
    rows[1].sources = vec![1];
    let old = PackV4::from_statements(p.terms().to_vec(), rows, p.metadata().clone())?;
    let previous = dir.path().join("old.pack");
    old.save(&previous)?;
    let before = fs::read(&previous)?;
    let next = dir.path().join("next.pack");
    let mut build = Command::new(env!("CARGO_BIN_EXE_ontokiln"));
    build
        .args(["build", "--profile", D, "--sources"])
        .arg(&data)
        .arg("--previous-pack")
        .arg(&previous)
        .arg("--pack")
        .arg(&next)
        .arg("--verify-full");
    for analyze in [false, true] {
        if analyze {
            build.args(["--analyze", "--include-recipe"]);
        }
        let out = build.output()?;
        let error = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success() && out.stdout.is_empty(), "{error}");
        assert!(
            error.contains("full rebuild mismatch at physical row 1"),
            "{error}"
        );
        assert!(!next.exists());
        assert_eq!(fs::read(&previous)?, before);
    }
    Ok(())
}
