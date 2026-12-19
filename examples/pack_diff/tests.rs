use super::*;
use ontokiln::{diff::compare_answers, engine::OntologyEngine};
use ontokiln_compiler::Source;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, path::Path};
fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}
use ontokiln_compiler::Rule;
use tempfile::tempdir;

fn build(dir: &Path, name: &str, data: &str, rules: &[Rule]) -> Result<PathBuf> {
    let path = dir.join("graph.nq");
    fs::write(&path, data)?;
    let source = Source {
        path,
        document_id: "graph.nq".into(),
        format: "nquads".into(),
        expected_sha256: sha(data.as_bytes()),
        base_iri: None,
    };
    let pack = dir.join(name);
    OntologyEngine::build(&[source], "datalog-v1", rules)?
        .0
        .save_pack(&pack)?;
    Ok(pack)
}

fn options(before: PathBuf, after: PathBuf) -> Args {
    Args::parse_from([
        "pack_diff".into(),
        "--before".into(),
        before.into_os_string(),
        "--after".into(),
        after.into_os_string(),
    ])
}

fn counts(d: &Value) -> (u64, u64) {
    (
        d["removed"]["count"].as_u64().unwrap(),
        d["added"]["count"].as_u64().unwrap(),
    )
}

#[test]
fn graph_moves_are_visible_even_when_union_and_ask_are_unchanged() -> Result<()> {
    let tmp = tempdir()?;
    let build_side = |file: &str, graph: &str| {
        build(
            tmp.path(),
            file,
            &format!("<urn:s> <urn:p> \"01\" <urn:{graph}> .\n<urn:s> <urn:p> \"1\" .\n"),
            &[],
        )
    };
    let mut args = options(build_side("a", "a")?, build_side("b", "z")?);
    let ask = tmp.path().join("has.rq");
    fs::write(&ask, "ASK { <urn:s> <urn:p> \"01\" }")?;
    args.files.query.push(ask);
    let diff = compare(&args)?;
    assert_eq!(counts(&diff["facts"]["closure"]), (1, 1));
    assert_eq!(
        diff["facts"]["asserted"]["removed"]["samples"][0],
        json!(["<urn:a>", "<urn:s>", "<urn:p>", "\"01\""])
    );
    assert_eq!(
        diff["facts"]["asserted"]["added"]["samples"][0][0],
        "<urn:z>"
    );
    assert_eq!(
        diff["queries"][0]["closure"],
        json!({"before":true,"after":true,"changed":false})
    );
    assert!(diff["shacl"].is_null());
    Ok(())
}

#[test]
fn promotion_and_rule_removal_have_different_closure_deltas() -> Result<()> {
    let tmp = tempdir()?;
    let seed = "<urn:s> <urn:p> <urn:o> .\n";
    let rules: Vec<Rule> = serde_json::from_value(json!([{
        "rule_id":"copy","head":["?s","<urn:q>","?o"],"body":[["?s","<urn:p>","?o"]]
    }]))?;
    let old = build(tmp.path(), "old", seed, &rules)?;
    let explicit = build(
        tmp.path(),
        "promote",
        &format!("{seed}<urn:s> <urn:q> <urn:o> .\n"),
        &rules,
    )?;
    let removed = build(tmp.path(), "remove", seed, &[])?;
    let query = tmp.path().join("repeat.rq");
    fs::write(
        &query,
        "SELECT ?x ?missing WHERE { VALUES ?n { 1 1 } ?x <urn:q> ?v }",
    )?;
    let mut args = options(old, explicit);
    args.files.query.push(query);
    args.files.samples = 1;
    let promoted = compare(&args)?;
    assert_eq!(counts(&promoted["facts"]["asserted"]), (0, 1));
    assert_eq!(counts(&promoted["facts"]["inferred"]), (1, 0));
    assert_eq!(counts(&promoted["facts"]["closure"]), (0, 0));
    assert_eq!(counts(&promoted["queries"][0]["closure"]["rows"]), (0, 0));
    assert_eq!(counts(&promoted["queries"][0]["asserted"]["rows"]), (0, 2));
    args.after = removed;
    let deleted = compare(&args)?;
    assert_eq!(counts(&deleted["facts"]["closure"]), (1, 0));
    let rows = &deleted["queries"][0]["closure"]["rows"];
    assert_eq!(counts(rows), (2, 0));
    assert_eq!(
        rows["removed"]["samples"],
        json!([{"x":{"type":"uri","value":"urn:s"}}])
    );
    args.files.max_rows = 1;
    let error = format!("{:#}", compare(&args).unwrap_err());
    assert!(error.contains("ResultBudgetExceeded"), "{error}");
    Ok(())
}

#[test]
fn external_shape_change_can_fail_the_same_pack() -> Result<()> {
    let tmp = tempdir()?;
    let pack = build(tmp.path(), "x", "<urn:s> <urn:p> <urn:o> .\n", &[])?;
    let mut args = options(pack.clone(), pack);
    let shape = |count: usize| -> Result<PathBuf> {
        let path = tmp.path().join(format!("shape{count}.ttl"));
        fs::write(
            &path,
            format!(
                "@prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:S> a sh:NodeShape ; sh:targetNode <urn:s> ; sh:property <urn:P> .
            <urn:P> sh:path <urn:p> ; sh:minCount {count} ."
            ),
        )?;
        Ok(path)
    };
    args.files.before_shapes.push(shape(1)?);
    args.files.after_shapes.push(shape(2)?);
    let result = compare(&args)?;
    assert_eq!(result["before"], result["after"]);
    assert_eq!(counts(&result["shacl"]["violations"]), (0, 1));
    assert_eq!(
        result["shacl"]["violations"]["added"]["samples"][0]["focus_node"],
        "urn:s"
    );
    assert_ne!(
        result["shacl"]["before"]["shape_sha256"],
        result["shacl"]["after"]["shape_sha256"]
    );
    fs::write(&args.files.after_shapes[0], "invalid turtle")?;
    assert!(compare(&args).is_err());
    Ok(())
}

#[test]
fn sequence_is_separate_from_term_identity_and_multiplicity() -> Result<()> {
    let row = |value: &str| json!({"a":{"type":"literal","value":value,"xml:lang":"en"}});
    let select = |rows: Vec<Value>| json!({"head":{"vars":["a"]},"results":{"bindings":rows}});
    let a = select(vec![row("1"), row("01"), json!({})]);
    let b = select(vec![json!({}), row("01"), row("1")]);
    let diff = compare_answers(&a, &b, 0)?;
    assert_eq!(diff["sequence_changed"], true);
    assert_eq!(counts(&diff["rows"]), (0, 0));
    let c = select(vec![row("1"), row("1"), json!({})]);
    let diff = compare_answers(&a, &c, 0)?;
    assert_eq!(counts(&diff["rows"]), (1, 1));
    assert_eq!(diff["rows"]["removed"]["samples"], json!([]));
    Ok(())
}
