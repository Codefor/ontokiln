//! Fixed mixed distribution. Use an external RSS guard for large runs.
use anyhow::{Result, ensure};
use ontokiln::engine::OntologyEngine;
use ontokiln_compiler::{Rule, Source};
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fmt::Write, fs, time::Instant};

fn main() -> Result<()> {
    let n: usize = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "1000000".into())
        .parse()?;
    ensure!((1000..=100_000_000).contains(&n) && n.is_multiple_of(1000));
    let dir = tempfile::tempdir()?;
    let root = dir.path();
    let mut docs = Vec::new();
    let start = Instant::now();
    for first in (0..n / 1000).step_by(100) {
        let mut text = String::from("@prefix : <urn:> .\n");
        for block in first..(first + 100).min(n / 1000) {
            for i in 0..19 {
                writeln!(text, ":n{block}_{i} :next :n{block}_{} .", i + 1)?;
            }
            for i in 0..181 {
                writeln!(text, ":hub :label \"{block}_{i}\" .")?;
            }
            for i in 0..200 {
                writeln!(text, ":b{block} :item :v{i} .")?;
            }
            for g in ["a", "b"] {
                writeln!(text, ":{g} {{")?;
                for i in 0..300 {
                    writeln!(text, ":b{block} :ref :v{i} .")?;
                }
                writeln!(text, "}}")?;
            }
        }
        let document_id = format!("{first}.trig");
        let path = root.join(&document_id);
        fs::write(&path, &text)?;
        docs.push(Source {
            path,
            document_id,
            format: "trig".into(),
            expected_sha256: format!("{:x}", Sha256::digest(text.as_bytes())),
            base_iri: None,
        });
    }
    let rules: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"copy","head":["?x","<urn:reach>","?y"],"body":[["?x","<urn:next>","?y"]]},
        {"rule_id":"walk","head":["?x","<urn:reach>","?z"],"body":[["?x","<urn:reach>","?y"],["?y","<urn:next>","?z"]]}
    ]))?;
    println!(
        "{}",
        json!({"suite":"mixed-v1","physical_asserted":n,"generate_ms":start.elapsed().as_millis()})
    );
    let start = Instant::now();
    let (e, stats) = OntologyEngine::build(&docs, "datalog-v1", &rules)?;
    let build_ms = start.elapsed().as_millis();
    let quads = e.pack().quad_count();
    ensure!(
        stats.explicit_facts == n
            && stats.inferred_facts == n / 1000 * 190
            && quads == n + n / 1000 * 190
    );
    println!(
        "{}",
        json!({"build_ms":build_ms,"quads":quads,"inferred":stats.inferred_facts,"rounds":stats.fixpoint_iterations})
    );
    let path = root.join("mixed.pack");
    let start = Instant::now();
    e.save_pack(&path)?;
    let save_ms = start.elapsed().as_millis();
    drop(e);
    let start = Instant::now();
    let loaded = OntologyEngine::load_pack(&path)?;
    let load_ms = start.elapsed().as_millis();
    ensure!(loaded.pack().quad_count() == quads);
    for (body, view, expected) in [
        ("<urn:n0_0> <urn:reach> ?v", View::Inferred, 19),
        ("<urn:n0_0> <urn:reach> ?v", View::Asserted, 0),
        ("<urn:b0> <urn:ref> ?v", View::Closure, 300),
        ("GRAPH ?g { <urn:b0> <urn:ref> ?v }", View::Asserted, 600),
        ("<urn:hub> <urn:label> ?v", View::Asserted, n / 1000 * 181),
    ] {
        let query = format!("SELECT (COUNT(*) AS ?n) WHERE {{ {body} }}");
        let result: Value = serde_json::from_slice(&loaded.query(&query, view)?)?;
        ensure!(
            result["results"]["bindings"][0]["n"]["value"]
                .as_str()
                .and_then(|v| v.parse::<usize>().ok())
                == Some(expected),
            "{query} got {result}"
        );
    }
    println!(
        "{}",
        json!({"status":"pass","scope":"serial_reload","save_ms":save_ms,
        "load_ms":load_ms,"pack_bytes":fs::metadata(&path)?.len()})
    );
    Ok(())
}
