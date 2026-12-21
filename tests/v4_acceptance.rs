use ontokiln::{
    delivery,
    diff::{Plan, compare},
    engine::OntologyEngine as Engine,
};
use ontokiln_compiler::{Rule, Source};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
};
type Row = (char, char, char);
// Independent least fixed point on two documents, including cycles, explicit
// promotion and duplicate support. Check every ordered transition, even no-ops.
#[test]
fn all_two_document_transitions_preserve_ground_truth_and_view_deltas() {
    let temp = tempfile::tempdir().unwrap();
    let dir = temp.path();
    let rules:Vec<Rule>=serde_json::from_str(r#"[
      {"rule_id":"p-to-q","head":["?s","<urn:q>","?o"],"body":[["?s","<urn:p>","?o"]]},
      {"rule_id":"walk","head":["?s","<urn:q>","?o"],"body":[["?s","<urn:q>","?i"],["?i","<urn:p>","?o"]]},
      {"rule_id":"disjoint","head":["?s","<urn:v>","?o"],"body":[["?s","<urn:u>","?o"]]}
    ]"#).unwrap();
    let edges = [
        ('a', 'p', 'b'),
        ('b', 'p', 'c'),
        ('a', 'p', 'c'),
        ('c', 'p', 'a'),
        ('a', 'p', 'b'),
        ('a', 'q', 'b'),
        ('b', 'q', 'a'),
        ('c', 'u', 'd'),
    ];
    let states: Vec<_> = (0..256)
        .map(|mask| {
            let mut texts = [String::new(), String::new()];
            let mut origins: BTreeMap<Row, Vec<u32>> = BTreeMap::new();
            for (i, &(s, p, o)) in edges.iter().enumerate() {
                if mask & (1 << i) != 0 {
                    texts[i / 4].push_str(&format!("<urn:{s}> <urn:{p}> <urn:{o}> .\n"));
                    origins.entry((s, p, o)).or_default().push((i / 4) as u32);
                }
            }
            let mut docs = Vec::new();
            for (doc, text) in texts.iter().enumerate() {
                let path = dir.join(format!("m{mask}-{doc}.ttl"));
                fs::write(&path, text).unwrap();
                docs.push(Source {
                    path,
                    format: "turtle".into(),
                    document_id: format!("{doc}.ttl"),
                    expected_sha256: format!("{:x}", Sha256::digest(text.as_bytes())),
                    base_iri: None,
                });
            }
            let asserted: BTreeSet<Row> = origins.keys().copied().collect();
            let mut all = asserted.clone();
            loop {
                let prev = all.clone();
                for &(s, p, v) in &prev {
                    if p == 'u' {
                        all.insert((s, 'v', v));
                    }
                    if p == 'p' {
                        all.insert((s, 'q', v));
                    }
                    if p == 'q' {
                        for &(x, y, z) in &asserted {
                            if v == x && y == 'p' {
                                all.insert((s, 'q', z));
                            }
                        }
                    }
                }
                if all == prev {
                    break;
                }
            }
            let inferred: BTreeSet<Row> = all.difference(&asserted).copied().collect();
            let full = Engine::build(&docs, "datalog-v1", &rules).unwrap().0;
            let pack = full.pack();
            assert_eq!(pack.quad_count(), all.len());
            for row in pack.statements() {
                let [_, s, p, o] = row
                    .quad
                    .map(|i| pack.term(i).and_then(|t| t.chars().nth(5)).unwrap_or(' '));
                let key = (s, p, o);
                assert!(all.contains(&key));
                assert_eq!(row.asserted, asserted.contains(&key));
                assert_eq!(
                    row.sources.to_vec(),
                    origins.get(&key).cloned().unwrap_or_default()
                );
            }
            (docs, full, [asserted, inferred, all])
        })
        .collect();
    let mut modes = BTreeMap::new();
    for (i, (_, base, a)) in states.iter().enumerate() {
        for (j, (docs, full, b)) in states.iter().enumerate() {
            let (new, _, report) = delivery::rebuild(base, docs, "datalog-v1", &rules).unwrap();
            *modes.entry(format!("{:?}", report.mode)).or_insert(0usize) += 1;
            let x = new.pack();
            let y = full.pack();
            assert_eq!(x.metadata(), y.metadata());
            assert_eq!(x.terms(), y.terms());
            assert!(x.statements().eq(y.statements()), "{i} to {j}");
            let limit = (i + j) % 3;
            let result = compare(
                base,
                &new,
                &Plan {
                    samples: limit,
                    ..Default::default()
                },
            )
            .unwrap();
            for (n, view) in ["asserted", "inferred", "closure"].iter().enumerate() {
                for (op, count) in [
                    ("removed", a[n].difference(&b[n]).count()),
                    ("added", b[n].difference(&a[n]).count()),
                ] {
                    let out = &result["facts"][*view][op];
                    assert_eq!(out["count"], count, "{i} to {j} {view} {op}");
                    assert_eq!(out["samples"].as_array().unwrap().len(), count.min(limit));
                }
            }
        }
    }
    assert_eq!(modes.values().sum::<usize>(), 65536);
    println!("modes {modes:?}");
}
