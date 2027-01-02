//! End-to-end, mounted snapshot to persisted Pack. Generate outside the timer.
//! Copy this driver unchanged to v0.4.0 to measure the identical workload.
use anyhow::{Result, ensure};
use ontokiln::{delivery, engine::OntologyEngine as Engine};
use ontokiln_compiler::{Rule, Source};
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{fmt::Write, fs, path::Path, time::Instant};

fn document(dir: &Path, name: &str, start: usize, end: usize, value: &str) -> Result<Source> {
    let mut data = String::new();
    for i in start..end {
        writeln!(data, "<urn:s{i}> <urn:p> <urn:{value}> .")?;
    }
    let path = dir.join(name);
    fs::write(&path, &data)?;
    Ok(Source {
        path,
        format: "turtle".into(),
        document_id: name.into(),
        expected_sha256: format!("{:x}", Sha256::digest(data.as_bytes())),
        base_iri: None,
    })
}

fn main() -> Result<()> {
    let n: usize = std::env::args()
        .nth(1)
        .unwrap_or_else(|| "100000".into())
        .parse()?;
    ensure!(n > 0 && n.is_multiple_of(10000));
    let rules: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"copy","head":["?x","<urn:q>","?y"],"body":[["?x","<urn:p>","?y"]]}
    ]))?;
    let profile = "datalog-v1";
    for divisor in [10000, 1000, 100, 10] {
        let k = n / divisor;
        let dir = tempfile::tempdir()?;
        let root = dir.path();
        let mut docs = vec![
            document(root, "fixed", 0, n - k, "a")?,
            document(root, "patch", n - k, n, "a")?,
        ];
        let previous = root.join("old");
        Engine::build(&docs, profile, &rules)?
            .0
            .save_pack(&previous)?;
        let old = Engine::load_pack(&previous)?;
        for op in ["insert", "update", "delete"] {
            let (start, end) = match op {
                "insert" => (n - k, n + k),
                "update" => (n - k, n),
                _ => (n, n),
            };
            docs[1] = document(
                root,
                "patch",
                start,
                end,
                if op == "update" { "b" } else { "a" },
            )?;
            let a = root.join(format!("inc-{op}"));
            let b = root.join(format!("full-{op}"));
            let now = Instant::now();
            let (inc, stats, reuse) = delivery::rebuild(&old, &docs, profile, &rules)?;
            let build_ms = now.elapsed().as_secs_f64() * 1e3;
            inc.save_pack(&a)?;
            let incremental_ms = now.elapsed().as_secs_f64() * 1e3;
            let now = Instant::now();
            let (full, _) = Engine::build(&docs, profile, &rules)?;
            let full_build_ms = now.elapsed().as_secs_f64() * 1e3;
            full.save_pack(&b)?;
            let full_ms = now.elapsed().as_secs_f64() * 1e3;
            ensure!(fs::read(a)? == fs::read(b)?);
            let expected = n - k + end - start;
            ensure!(
                stats.explicit_facts as usize == expected
                    && stats.inferred_facts as usize == expected
            );
            for (pred, view) in [("p", View::Asserted), ("q", View::Inferred)] {
                for (i, value, found) in [
                    (0, "a", true),
                    (n - k, "a", op == "insert"),
                    (n - k, "b", op == "update"),
                    (n, "a", op == "insert"),
                ] {
                    let q = format!("ASK {{ <urn:s{i}> <urn:{pred}> <urn:{value}> }}");
                    ensure!(
                        serde_json::from_slice::<Value>(&inc.query(&q, view)?)?["boolean"] == found
                    );
                    ensure!(
                        serde_json::from_slice::<Value>(&old.query(&q, view)?)?["boolean"]
                            == (i < n && value == "a")
                    );
                }
            }
            println!(
                "{}",
                json!({"n":n,"changed":k,"operation":op,"reuse":reuse,"build_ms":build_ms,
                "full_build_ms":full_build_ms,"incremental_ms":incremental_ms,"full_ms":full_ms,
                "ratio":incremental_ms/full_ms,"status":"pass"})
            );
        }
    }
    Ok(())
}
