//! Pack v4 is the only supported CLI artifact format.
use serde_json::Value;
use std::fs;
use std::process::Command;
use tempfile::tempdir;

fn cli(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_ontokiln"))
        .args(args)
        .output()
        .unwrap()
}

#[test]
fn build_query_validate_and_inspect_use_only_pack_v4() {
    let root = tempdir().unwrap();
    let rdf = root.path().join("rdf");
    fs::create_dir(&rdf).unwrap();
    fs::write(
        rdf.join("schema.ttl"),
        "<urn:Dog> <http://www.w3.org/2000/01/rdf-schema#subClassOf> <urn:Animal> .",
    )
    .unwrap();
    fs::write(
        rdf.join("facts.nt"),
        "<urn:Fido> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <urn:Dog> .",
    )
    .unwrap();
    let pack = root.path().join("graph.pack");
    let query = root.path().join("query.rq");
    fs::write(&query, "ASK WHERE { <urn:Fido> a <urn:Animal> }").unwrap();
    let source = rdf.to_str().unwrap();
    let target = pack.to_str().unwrap();
    let query_path = query.to_str().unwrap();

    let build = cli(&["build", "--sources", source, "--pack", target]);
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let reply: Value = serde_json::from_slice(&build.stdout).unwrap();
    assert_eq!(reply["format"], "ontokiln-pack/v4");
    assert_eq!(reply["explicit_facts"], 2);
    assert_eq!(reply["inferred_facts"], 1);
    assert_eq!(reply["fixpoint_reached"], true);

    let answer = cli(&["query", "--pack", target, "--query", query_path]);
    assert!(
        answer.status.success(),
        "{}",
        String::from_utf8_lossy(&answer.stderr)
    );
    let answer: Value = serde_json::from_slice(&answer.stdout).unwrap();
    assert_eq!(answer["boolean"], true);

    let report = cli(&["validate", "--pack", target]);
    assert!(
        report.status.success(),
        "{}",
        String::from_utf8_lossy(&report.stderr)
    );
    let report: Value = serde_json::from_slice(&report.stdout).unwrap();
    assert_eq!(report["checked_shapes"], 0);

    let inspect = cli(&["inspect", "--pack", target]);
    assert!(
        inspect.status.success(),
        "{}",
        String::from_utf8_lossy(&inspect.stderr)
    );
    let inspect: Value = serde_json::from_slice(&inspect.stdout).unwrap();
    assert_eq!(inspect["version"], 4);
    assert_eq!(inspect["quads"], 3);
}

#[test]
fn legacy_pack_format_is_rejected_without_fallback() {
    let dir = tempdir().unwrap();
    let path = dir.path().join("obsolete.pack");
    let mut bytes = b"ONTOKILN".to_vec();
    bytes.extend_from_slice(&3_u32.to_le_bytes());
    bytes.extend_from_slice(&0_u64.to_le_bytes());
    // Valid-size obsolete files reach the explicit unsupported-version gate.
    bytes.resize(128, 0);
    fs::write(&path, bytes).unwrap();
    let inspect = cli(&["inspect", "--pack", path.to_str().unwrap()]);
    assert!(!inspect.status.success());
    assert!(String::from_utf8_lossy(&inspect.stderr).contains("unsupported Pack format v3"));
}

#[test]
fn controlled_cli_separates_answers_from_diagnostics_and_keeps_shape_dependencies() {
    let dir = tempdir().unwrap();
    let root = dir.path();
    let rdf = root.join("rdf");
    fs::create_dir(&rdf).unwrap();
    fs::write(rdf.join("input.ttl"), "<urn:s> <urn:p> 1, 2 .").unwrap();
    let pack = root.join("v4.pack");
    let pack = pack.to_str().unwrap();
    assert!(
        cli(&["build", "--sources", rdf.to_str().unwrap(), "--pack", pack])
            .status
            .success()
    );
    let text = root.join("q.rq");
    fs::write(&text, "SELECT ?o WHERE { <urn:s> <urn:p> ?o } ORDER BY ?o").unwrap();
    let run = |extra: &[&str]| {
        let mut args = vec!["query", "--pack", pack, "--query", text.to_str().unwrap()];
        args.extend_from_slice(extra);
        cli(&args)
    };
    let plain = run(&[]);
    assert!(plain.status.success() && plain.stderr.is_empty());
    let traced = run(&["--analyze"]);
    assert_eq!(traced.stdout, plain.stdout);
    let trace: Value = serde_json::from_slice(&traced.stderr).unwrap();
    assert_eq!(trace["explanation"]["plan"]["number of results"], 2);
    assert_eq!(trace["status"], "complete");
    let stopped = run(&["--max-scan-rows", "1"]);
    assert!(stopped.stdout.is_empty());
    assert_eq!(stopped.status.code(), Some(2));
    assert_eq!(
        serde_json::from_slice::<Value>(&stopped.stderr).unwrap()["status"],
        "scan_budget_exceeded"
    );
    let limited = run(&["--max-rows", "1", "--allow-truncation"]);
    assert_eq!(
        serde_json::from_slice::<Value>(&limited.stderr).unwrap()["status"],
        "truncated"
    );
    assert_eq!(
        serde_json::from_slice::<Value>(&limited.stdout).unwrap()["results"]["bindings"]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    for (limit, query, status, key) in [
        (
            "--max-plan-rows",
            "SELECT (COUNT(*) AS ?n) WHERE { VALUES ?s { 1 2 } }",
            "plan_budget_exceeded",
            "plan_rows",
        ),
        (
            "--max-join-candidates",
            "SELECT (COUNT(*) AS ?n) WHERE { VALUES ?s { 1 2 } VALUES ?t { 3 4 } }",
            "join_budget_exceeded",
            "join_candidates",
        ),
        (
            "--max-sort-comparisons",
            "SELECT ?s WHERE { VALUES ?s { 2 1 } } ORDER BY ?s",
            "sort_budget_exceeded",
            "sort_comparisons",
        ),
        (
            "--max-buffered-rows",
            "SELECT ?x WHERE { VALUES ?x { 3 1 2 } } ORDER BY ?x",
            "buffer_budget_exceeded",
            "peak_buffered_rows",
        ),
        (
            "--max-path-steps",
            "ASK { <urn:s> <urn:p>+ ?x }",
            "path_budget_exceeded",
            "path_steps",
        ),
    ] {
        fs::write(&text, query).unwrap();
        let output = run(&[limit, "0"]);
        assert_eq!(output.status.code(), Some(2), "{limit}");
        assert!(output.stdout.is_empty());
        let report: Value = serde_json::from_slice(&output.stderr).unwrap();
        assert_eq!(report["status"], status);
        assert_eq!(report[key], 0);
    }
    let a = root.join("root.ttl");
    let b = root.join("part.ttl");
    fs::write(&a,"@prefix sh: <http://www.w3.org/ns/shacl#> . <urn:S> a sh:NodeShape; sh:targetNode <urn:s>, <urn:t>; sh:property <urn:P> .").unwrap();
    fs::write(
        &b,
        "@prefix sh: <http://www.w3.org/ns/shacl#> . <urn:P> sh:path <urn:p>; sh:maxCount 1 .",
    )
    .unwrap();
    let mut args = vec![
        "validate",
        "--pack",
        pack,
        "--shapes",
        a.to_str().unwrap(),
        "--shapes",
        b.to_str().unwrap(),
        "--shape",
        "<urn:S>",
        "--focus",
        "<urn:s>",
    ];
    let checked = cli(&args);
    assert!(checked.status.success(), "{:?}", checked.stderr);
    let value: Value = serde_json::from_slice(&checked.stdout).unwrap();
    assert_eq!(value["report"]["target_count"], 1);
    assert_eq!(value["violations"], 1);
    assert!(value["report"].get("provenance").is_none());
    args.push("--provenance");
    let checked = cli(&args);
    assert!(checked.status.success(), "{:?}", checked.stderr);
    let traced: Value = serde_json::from_slice(&checked.stdout).unwrap();
    assert_eq!(
        traced["report"]["provenance"]["documents"]["shapes:1"]["document_id"],
        "shapes-1"
    );
    let detail = &traced["report"]["violations"][0]["provenance"];
    assert_eq!(detail["shape_documents"], serde_json::json!(["shapes:1"]));
    assert_eq!(detail["data"]["status"], "no_value");
}
