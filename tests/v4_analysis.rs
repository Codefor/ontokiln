//! Caller-oriented tests. Independent oracles use ordinary Rust values,
//! without asking the engine for any expected query answers.
use anyhow::Result;
use ontokiln::{
    delivery::{self, Recipe},
    diff::{self, Plan},
    engine::{OntologyEngine, explain},
    scenario::{self, Limits, Request},
};
use ontokiln_compiler::{Rule, Source};
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fs, path::Path, process::Command};
use tempfile::tempdir;

const EXAMPLE: &str = include_str!("../examples/scenarios/finite.json");
const SEED: &str = "<urn:s> <urn:p> <urn:o> .\n";
fn source(dir: &Path, data: &str) -> Source {
    let path = dir.join("data.ttl");
    fs::write(&path, data).unwrap();
    Source {
        path,
        format: "turtle".into(),
        document_id: "data.ttl".into(),
        expected_sha256: format!("{:x}", Sha256::digest(data.as_bytes())),
        base_iri: None,
    }
}
fn engine() -> OntologyEngine {
    let tmp = tempdir().unwrap();
    OntologyEngine::build(&[source(tmp.path(), SEED)], "datalog-v1", &[])
        .unwrap()
        .0
}
fn fixture() -> Request {
    serde_json::from_str(EXAMPLE).unwrap()
}

#[test]
fn multivalued_inputs_exact_branches_and_local_witnesses() -> Result<()> {
    let engine = engine();
    let mut request = fixture();
    request.known.clear();
    let limits = Limits::default();
    let result = scenario::evaluate(&engine, &request, View::Closure, &limits)?;
    let summary = &result["summary"];
    assert_eq!(
        summary["unknown"],
        json!(["<urn:color>", "<urn:region>", "<urn:tier>"])
    );
    assert_eq!(
        summary["affects_results"],
        json!(["<urn:region>", "<urn:tier>"])
    );
    let worlds = result["alternatives"].as_array().unwrap();
    assert_eq!(worlds.len(), 12);
    for w in worlds {
        let a = &w["requires"];
        let mut expected = vec!["urn:standard"];
        if a["<urn:region>"] == "<urn:west>" {
            expected.push("urn:west");
        }
        if a["<urn:region>"] == "<urn:east>" && a["<urn:tier>"] == "\"plus\"" {
            expected.insert(0, "urn:east");
        }
        assert_eq!(
            w["overlay"][1]["facts"].as_array().unwrap().len(),
            expected.len() - 1
        );
        let actual: Vec<_> = w["answer"]["results"]["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .map(|r| r["branch"]["value"].as_str().unwrap())
            .collect();
        assert_eq!(actual, expected);
    }
    let rows = summary["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 3);
    for row in rows {
        let branch = row["row"]["branch"]["value"].as_str().unwrap();
        let certain = branch == "urn:standard";
        assert_eq!(row["min"], usize::from(certain));
        assert_eq!(row["max"], 1);
        let witnesses = row["witnesses"].as_object().unwrap();
        assert_eq!(
            witnesses.len(),
            match branch {
                "urn:east" => 2,
                "urn:west" => 1,
                _ => 0,
            }
        );
        for (key, pair) in witnesses {
            let left = &worlds[pair[0].as_u64().unwrap() as usize];
            let right = &worlds[pair[1].as_u64().unwrap() as usize];
            for input in request.program.domains.keys() {
                assert_eq!(
                    left["requires"][input] != right["requires"][input],
                    input == key
                );
            }
            let has = |w: &Value| {
                w["answer"]["results"]["bindings"]
                    .as_array()
                    .unwrap()
                    .contains(&row["row"])
            };
            assert_ne!(has(left), has(right));
        }
    }
    request.expect_version = Some(result["version"].as_str().unwrap().to_owned());
    scenario::verify(&engine, &request, View::Closure, &limits, &result)?;
    let mut tampered = result.clone();
    tampered["alternatives"][0]["overlay"][0]["facts"][0][2] = json!("<urn:edited>");
    assert!(scenario::verify(&engine, &request, View::Closure, &limits, &tampered).is_err());
    assert!(scenario::evaluate(&engine, &request, View::Asserted, &limits).is_err());
    request.program.query = "ASK {}".into();
    assert!(scenario::evaluate(&engine, &request, View::Closure, &limits).is_err());
    Ok(())
}

#[test]
fn budgets_are_shared_across_worlds_and_fail_closed() -> Result<()> {
    let engine = engine();
    let mut request = fixture();
    request.program.query = "SELECT ?a WHERE { VALUES ?a { 1 1 } }".into();
    let run = |l: &Limits| scenario::evaluate(&engine, &request, View::Closure, l);
    let mut limits = Limits::default();
    limits.query.max_rows = Some(12);
    limits.query.allow_truncation = true;
    limits.query.analyze = true;
    let success = run(&limits)?;
    assert_eq!(success["summary"]["rows"][0]["min"], 2);
    assert_eq!(success["summary"]["rows"][0]["max"], 2);
    assert_eq!(success["summary"]["affects_results"], json!([]));
    assert_eq!(success["metrics"].as_array().unwrap().len(), 6);
    let total: u64 = success["metrics"]
        .as_array()
        .unwrap()
        .iter()
        .map(|m| m["scan_rows"].as_u64().unwrap())
        .sum();
    assert!(total > 0);
    limits.query.max_scan_rows = Some(total - 1);
    assert!(
        run(&limits)
            .unwrap_err()
            .to_string()
            .contains("ScanBudgetExceeded")
    );
    limits.query.max_scan_rows = Some(total);
    limits.query.max_rows = Some(11);
    assert!(
        run(&limits)
            .unwrap_err()
            .to_string()
            .contains("ResultBudgetExceeded")
    );
    limits.query.max_rows = Some(12);
    limits.max_worlds = 5;
    assert!(run(&limits).is_err());
    limits.max_worlds = 6;
    limits.max_derived_facts = 32; // 6 * 5 inputs + 3 selected edges
    assert!(run(&limits).is_err());
    limits.max_derived_facts = 33;
    limits.max_intermediate_rows = 32;
    assert!(run(&limits).is_err());
    limits.max_intermediate_rows = 33;
    run(&limits)?;
    limits.query.cancellation.cancel();
    assert!(run(&limits).is_err());
    let q: Value =
        serde_json::from_slice(&engine.query("ASK { ?s <urn:eligible> ?o }", View::Closure)?)?;
    assert_eq!(q["boolean"], false);
    Ok(())
}

fn condition(query: &str) -> Result<Request> {
    Ok(serde_json::from_value(json!({
        "program": {"input_predicate":"<urn:input>", "domains":{"<urn:k>":["<urn:east>","<urn:west>"]}, "query":query},
        "known":{"<urn:k>":"<urn:east>"}
    }))?)
}

#[test]
fn scenario_rejects_reserved_writes_before_deduplication() -> Result<()> {
    let engine = engine();
    let eval = |r: &Request| scenario::evaluate(&engine, r, View::Closure, &Limits::default());
    let mut req = condition("ASK { <urn:k> <urn:input> <urn:west> }")?;
    assert_eq!(eval(&req)?["summary"]["ask"], "certain_false");
    for trace in [false, true] {
        req.trace = trace;
        for write in [
            "CONSTRUCT { <urn:k> <urn:input> <urn:west> } WHERE {}",
            "SELECT ?s ?p ?o WHERE { VALUES (?s ?p ?o) { (<urn:k> <urn:input> <urn:west>) } }",
            // Even a duplicate of the injected fact is a write to a reserved predicate.
            "CONSTRUCT { ?s ?p ?o } WHERE { ?s ?p ?o FILTER (?p = <urn:input>) }",
        ] {
            req.program.derived = vec![write.into()];
            assert!(
                eval(&req)
                    .unwrap_err()
                    .to_string()
                    .contains("reserved input predicate")
            );
        }
    }
    // Without an injection stage the first user step must still be checked.
    req.known.clear();
    req.program.domains.clear();
    req.program.derived = vec!["CONSTRUCT { <urn:k> <urn:input> <urn:west> } WHERE {}".into()];
    assert!(
        eval(&req)
            .unwrap_err()
            .to_string()
            .contains("reserved input predicate")
    );
    Ok(())
}

#[test]
fn scenario_private_values_do_not_bind_user_queries() -> Result<()> {
    let engine = engine();
    let eval = |r: &Request| scenario::evaluate(&engine, r, View::Closure, &Limits::default());
    let mut req = condition("ASK { VALUES (?__s ?__p ?__o) {} }")?;
    let plain: Value = serde_json::from_slice(&engine.query(&req.program.query, View::Closure)?)?;
    assert_eq!(plain["boolean"], false);
    assert_eq!(eval(&req)?["summary"]["ask"], "certain_false");
    req.program.query = "ASK { VALUES (?__s ?__p ?__o) { (1 2 3) } FILTER (?__o = 3) }".into();
    assert_eq!(eval(&req)?["summary"]["ask"], "certain_true");
    req.program.derived =
        vec!["CONSTRUCT { <urn:q> <urn:p> ?__o } WHERE { VALUES (?__s ?__p ?__o) {} }".into()];
    req.program.query = "ASK { <urn:q> <urn:p> ?v }".into();
    assert_eq!(eval(&req)?["summary"]["ask"], "certain_false");
    // Repeating the exact internal text must not give a user stage special privileges.
    req.program.derived = vec![
        "CONSTRUCT { ?__s ?__p ?__o } WHERE { VALUES (?__s ?__p ?__o) {} }".into(),
        "CONSTRUCT { <urn:q> <urn:p> ?v } WHERE { <urn:k> <urn:input> ?v }".into(),
    ];
    assert_eq!(eval(&req)?["summary"]["ask"], "certain_true");
    Ok(())
}

#[test]
fn scenario_preserves_direction_in_domains_and_temporary_facts() -> Result<()> {
    let engine = engine();
    let limits = Limits::default();
    let req: Request = serde_json::from_value(json!({
        "program":{"input_predicate":"<urn:input>",
        "domains":{"<urn:k>":["\"text\"@en--ltr", "\"text\"@en--rtl"]},
        "query":"ASK { <urn:k> <urn:input> \"text\"@en--ltr . <urn:k> <urn:fact> \"text\"@en--rtl }"},
        "facts":[["<urn:k>", "<urn:fact>", "\"text\"@en--rtl"]], "trace":true
    }))?;
    let result = scenario::evaluate(&engine, &req, View::Closure, &limits)?;
    assert_eq!(result["summary"]["ask"], "unknown");
    assert_eq!(result["summary"]["affects_results"], json!(["<urn:k>"]));
    for (i, dir) in ["ltr", "rtl"].iter().enumerate() {
        let world = &result["alternatives"][i];
        assert_eq!(world["answer"]["boolean"], i == 0);
        assert_eq!(
            world["overlay"][0]["facts"],
            json!([
                ["<urn:k>", "<urn:fact>", "\"text\"@en--rtl"],
                ["<urn:k>", "<urn:input>", format!("\"text\"@en--{dir}")]
            ])
        );
    }
    scenario::verify(&engine, &req, View::Closure, &limits, &result)?;
    let mut select = req;
    select.program.query = "SELECT ?v WHERE { <urn:k> <urn:input> ?v }".into();
    let answer = scenario::evaluate(&engine, &select, View::Closure, &limits)?;
    let rows = answer["summary"]["rows"].as_array().unwrap();
    assert_eq!(rows.len(), 2);
    for dir in ["ltr", "rtl"] {
        assert!(
            rows.iter()
                .any(|r| r["row"]["v"]["its:dir"] == dir && r["status"] == "possible")
        );
    }
    Ok(())
}

#[test]
fn deep_analysis_preserves_answers_and_replayable_reports() -> Result<()> {
    let dir = tempdir()?;
    let pack = dir.path().join("data.pack");
    engine().save_pack(&pack)?;
    let query = dir.path().join("query.rq");
    let request = dir.path().join("request.json");
    let saved = dir.path().join("report.json");
    let command = || {
        let mut cmd = Command::new(env!("CARGO_BIN_EXE_ontokiln"));
        cmd.args(["query", "--pack"]).arg(&pack);
        cmd
    };
    // 67 extensions used to fail in the analyzer. At 60 the standalone
    // plan parsed, but its surrounding scenario report could not be read.
    for n in [67, 60] {
        let mut text = format!("SELECT ?x{n} WHERE {{ <urn:s> <urn:p> ?x0 . ");
        for i in 0..n {
            text.push_str(&format!("BIND(STR(?x{i}) AS ?x{}) ", i + 1));
        }
        text.push('}');
        fs::write(&query, &text)?;
        let plain = command().arg("--query").arg(&query).output()?;
        assert!(plain.status.success());
        let expected: Value = serde_json::from_slice(&plain.stdout)?;
        assert_eq!(
            expected["results"]["bindings"],
            json!([{format!("x{n}"):{"type":"literal","value":"urn:o"}}])
        );
        let analyzed = command()
            .args(["--analyze", "--query"])
            .arg(&query)
            .output()?;
        assert!(
            analyzed.status.success(),
            "{}",
            String::from_utf8_lossy(&analyzed.stderr)
        );
        assert_eq!(plain.stdout, analyzed.stdout);
        let metrics: Value = serde_json::from_slice(&analyzed.stderr)?;
        assert_eq!(metrics["status"], "complete");
        let mut node = &metrics["explanation"]["plan"];
        for _ in 0..48 {
            node = &node["children"][0];
        }
        assert_eq!(node["children_truncated"], true);
        assert_eq!(node["children"], json!([]));
        let denied = command()
            .args(["--analyze", "--max-scan-rows", "0", "--query"])
            .arg(&query)
            .output()?;
        assert_eq!(denied.status.code(), Some(2));
        assert!(denied.stdout.is_empty());
        assert_eq!(
            serde_json::from_slice::<Value>(&denied.stderr)?["status"],
            "scan_budget_exceeded"
        );
        fs::write(&request, serde_json::to_vec(&condition(&text)?)?)?;
        let out = command()
            .args(["--analyze", "--scenario"])
            .arg(&request)
            .output()?;
        assert!(
            out.status.success(),
            "{}",
            String::from_utf8_lossy(&out.stderr)
        );
        let report: Value = serde_json::from_slice(&out.stdout)?;
        assert_eq!(report["alternatives"][0]["answer"], expected);
        fs::write(&saved, out.stdout)?;
        let check = command()
            .arg("--scenario")
            .arg(&request)
            .arg("--verify-scenario")
            .arg(&saved)
            .output()?;
        assert!(
            check.status.success(),
            "{}",
            String::from_utf8_lossy(&check.stderr)
        );
    }
    Ok(())
}

#[test]
fn typed_values_preserve_literals_unknowns_and_request_isolation() -> Result<()> {
    let engine = engine();
    let mut request: Request = serde_json::from_value(json!({
      "program":{"input_predicate":"<urn:value>","domains":{"<urn:key>":["\"red\"@en","\"red\"@fr"]},
      "query":"ASK { <urn:key> <urn:value> \"red\"@fr }"}
    }))?;
    let eval = |r: &Request| scenario::evaluate(&engine, r, View::Closure, &Limits::default());
    assert_eq!(eval(&request)?["summary"]["ask"], "unknown");
    std::thread::scope(|threads| {
        for i in 0..8 {
            let mut r = request.clone();
            threads.spawn(move || {
                let (token, answer) = if i % 2 == 0 {
                    ("\"red\"@en", "certain_false")
                } else {
                    ("\"red\"@fr", "certain_true")
                };
                r.known.insert("<urn:key>".into(), token.into());
                assert_eq!(eval(&r).unwrap()["summary"]["ask"], answer);
            });
        }
    });
    request.known.insert("<urn:key>".into(), "\"red\"".into());
    assert!(eval(&request).is_err());
    request.known.clear();
    request.facts.push([
        "<urn:key>".into(),
        "<urn:value>".into(),
        "\"red\"@fr".into(),
    ]);
    assert!(eval(&request).is_err());
    request.facts.clear();
    request
        .program
        .domains
        .get_mut("<urn:key>")
        .unwrap()
        .push("\"red\"@en".into());
    assert!(eval(&request).is_err());
    let mut bad = fixture();
    bad.program.input_predicate = "<urn:p>".into();
    assert!(eval(&bad).is_err());
    bad = fixture();
    bad.program.query = "ASK { SERVICE <urn:remote> { ?s ?p ?o } }".into();
    assert!(eval(&bad).is_err());
    Ok(())
}

#[test]
fn property_list_explanation_reconstructs_asserted_recipe_only() -> Result<()> {
    let tmp = tempdir()?;
    let data = "@prefix owl:<http://www.w3.org/2002/07/owl#> .
         <urn:chain> owl:propertyChainAxiom ( <urn:p> [ owl:inverseOf <urn:q> ] ) .
         <urn:a> <urn:p> <urn:m> . <urn:b> <urn:q> <urn:m> .";
    let (engine, _, phases) =
        delivery::build(&[source(tmp.path(), data)], "rdfs-property-chain-v1", &[])?;
    assert_eq!(
        phases.iter().map(|s| s.phase).collect::<Vec<_>>(),
        ["prepare", "normalize", "materialize", "pack", "initialize"]
    );
    let receipt = Recipe::new(engine.pack(), &[])?;
    let reader = receipt.explainer(engine.pack())?;
    let target = explain::Fact(
        None,
        "<urn:a>".into(),
        "<urn:chain>".into(),
        "<urn:b>".into(),
    );
    let proof = reader.explain(&target, explain::Limits::default())?;
    reader.verify(&target, &proof, 64)?;
    assert_eq!(proof.steps.len(), 3);
    assert!(
        reader
            .explain(
                &explain::Fact(None, target.3.clone(), target.2.clone(), target.1.clone()),
                explain::Limits::default()
            )
            .is_err()
    );
    Ok(())
}

#[test]
fn differences_bind_recipes_and_preserve_transitions() -> Result<()> {
    let dir = tempdir()?;
    let seeds = [source(dir.path(), SEED)];
    let rules: Vec<Rule> = serde_json::from_value(
        json!([{"rule_id":"copy","head":["?s","<urn:q>","?o"],"body":[["?s","<urn:p>","?o"]]}]),
    )?;
    let old = OntologyEngine::build(&seeds, "datalog-v1", &rules)?.0;
    let new = OntologyEngine::build(&seeds, "datalog-v1", &[])?.0;
    let (mut r1, r2) = (
        Recipe::new(old.pack(), &rules)?,
        Recipe::new(new.pack(), &[])?,
    );
    let queries = [(
        "read".to_owned(),
        "SELECT ?o WHERE { <urn:s> <urn:q> ?o }".to_owned(),
    )];
    let compare = |r: &Recipe| {
        diff::compare(
            &old,
            &new,
            &Plan {
                queries: &queries,
                recipes: Some((r, &r2)),
                ..Default::default()
            },
        )
    };
    let report = compare(&r1)?;
    assert_eq!(
        report["rules"]["user_rules"]["removed"]["samples"][0]["id"],
        "copy"
    );
    assert_eq!(report["facts"]["inferred"]["removed"]["count"], 1);
    assert_eq!(
        report["queries"][0]["closure"]["rows"]["removed"]["count"],
        1
    );
    assert_eq!(
        report["queries"][0]["metrics"]["closure"]["before"]["solution_rows"],
        1
    );
    assert_eq!(report["documents"]["removed"]["count"], 0);
    assert!(compare(&r2).is_err());
    r1.rules[0].head[1] = "<urn:x>".to_string();
    assert!(compare(&r1).is_err());
    Ok(())
}

#[test]
fn cli_receipt_replay_comparison_and_atomic_rejection() -> Result<()> {
    let d = tempdir()?;
    let path = |name: &str| d.path().join(name).to_str().unwrap().to_owned();
    let (pack, other, receipt, saved, goal) = (
        path("a.pack"),
        path("b.pack"),
        path("build.json"),
        path("report.json"),
        "examples/replay/field-goal.json",
    );
    let run = |args: &[&str], success: bool| {
        let out = Command::new(env!("CARGO_BIN_EXE_ontokiln"))
            .args(args)
            .output()
            .unwrap();
        assert_eq!(
            out.status.success(),
            success,
            "{args:?}: {:?}",
            String::from_utf8_lossy(&out.stderr)
        );
        if !success {
            assert!(out.stdout.is_empty());
        }
        out
    };
    let build = run(
        &[
            "build",
            "--sources",
            "examples/scenarios/ontology",
            "--rules",
            "examples/replay/field-rules.json",
            "--pack",
            &pack,
            "--include-recipe",
            "--analyze",
        ],
        true,
    );
    let detail: Value = serde_json::from_slice(&build.stderr)?;
    assert_eq!(detail["phases"].as_array().unwrap().len(), 6);
    let check_memory = |phase: &Value| {
        assert!(phase["elapsed_ms"].as_f64().unwrap() >= 0.);
        if let Some(rss) = phase["rss_kib"].as_u64() {
            assert!(phase["sampled_peak_kib"].as_u64().unwrap() >= rss);
            assert!(phase["samples"].as_u64().unwrap() >= 1);
        }
    };
    for phase in detail["phases"].as_array().unwrap() {
        check_memory(phase);
    }
    let shapes = path("shape.ttl");
    fs::write(
        &shapes,
        "@prefix sh:<http://www.w3.org/ns/shacl#> .
        <urn:Shape> a sh:NodeShape ; sh:targetNode <urn:s> ; sh:class <urn:Missing> .",
    )?;
    let validation = run(
        &[
            "validate",
            "--pack",
            &pack,
            "--shapes",
            &shapes,
            "--analyze",
            "--provenance",
        ],
        true,
    );
    let metrics: Value = serde_json::from_slice(&validation.stderr)?;
    let report: Value = serde_json::from_slice(&validation.stdout)?;
    assert_eq!(metrics["load"]["phase"], "load");
    assert_eq!(metrics["phase"]["phase"], "validate");
    check_memory(&metrics["load"]);
    check_memory(&metrics["phase"]);
    assert_eq!(metrics["stages"]["native_graph_builds"], 1);
    for field in ["evaluation_ms", "native_graph_ms", "report_ms"] {
        assert!(metrics["stages"][field].as_f64().unwrap() >= 0.);
    }
    assert_eq!(metrics["targets"], 1);
    assert_eq!(metrics["violations"], 1);
    assert_eq!(metrics["violations"], report["violations"]);
    fs::write(&receipt, build.stdout)?;
    let normal = run(
        &[
            "build",
            "--sources",
            "examples/scenarios/ontology",
            "--pack",
            &other,
        ],
        true,
    );
    assert!(normal.stderr.is_empty());
    assert!(
        serde_json::from_slice::<Value>(&normal.stdout)?
            .get("recipe")
            .is_none()
    );
    let proof = run(
        &[
            "inspect",
            "--pack",
            &pack,
            "--explain",
            goal,
            "--recipe",
            &receipt,
        ],
        true,
    );
    fs::write(&saved, proof.stdout)?;
    run(
        &[
            "inspect",
            "--pack",
            &pack,
            "--explain",
            goal,
            "--recipe",
            &receipt,
            "--verify",
            &saved,
        ],
        true,
    );
    run(
        &[
            "inspect",
            "--pack",
            &other,
            "--explain",
            goal,
            "--recipe",
            &receipt,
        ],
        false,
    );
    let file = path("read.rq");
    fs::write(
        &file,
        "SELECT ?s WHERE { ?s <urn:ontokiln:lab:dependsOn> ?v }",
    )?;
    let comparison = run(
        &[
            "inspect",
            "--pack",
            &pack,
            "--compare",
            &other,
            "--query",
            &file,
        ],
        true,
    );
    let delta: Value = serde_json::from_slice(&comparison.stdout)?;
    assert!(
        delta["queries"][0]["closure"]["rows"]["removed"]["count"]
            .as_u64()
            .unwrap()
            > 0
    );
    run(
        &[
            "inspect",
            "--pack",
            &pack,
            "--compare",
            &other,
            "--query",
            &file,
            "--max-rows",
            "0",
        ],
        false,
    );
    let scenario = "examples/scenarios/finite.json";
    let first = run(
        &[
            "query",
            "--pack",
            &pack,
            "--scenario",
            scenario,
            "--analyze",
        ],
        true,
    );
    fs::write(&saved, first.stdout)?;
    run(
        &[
            "query",
            "--pack",
            &pack,
            "--scenario",
            scenario,
            "--verify-scenario",
            &saved,
        ],
        true,
    );
    run(
        &[
            "query",
            "--pack",
            &other,
            "--scenario",
            scenario,
            "--verify-scenario",
            &saved,
        ],
        false,
    );
    run(
        &[
            "query",
            "--pack",
            &pack,
            "--scenario",
            scenario,
            "--max-worlds",
            "5",
        ],
        false,
    );
    run(
        &[
            "query",
            "--pack",
            &pack,
            "--scenario",
            scenario,
            "--query",
            &file,
        ],
        false,
    );
    Ok(())
}
