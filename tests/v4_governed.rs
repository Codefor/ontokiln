//! Independent resource boundaries and semantic checks for the compiled entry.
use View::{Asserted, Closure, Inferred};
use ontokiln::engine::{OntologyEngine, governed::*};
use ontokiln_compiler::{v4::Source, v4_materialize::Rule};
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::fmt::Write as _;
use std::{fs, process::Command, sync::Barrier};

const READ: &str = "SELECT ?x WHERE { ?x <urn:p> ?y . ?y <urn:q> ?z }";
const COUNT: &str = "SELECT (COUNT(*) AS ?n) WHERE { ?x <urn:p> ?y . ?y <urn:q> ?z }";
const BIG: Limits = Limits {
    bytes: 65536,
    work: 1_000_000,
};
fn source(dir: &std::path::Path, skew: bool) -> Source {
    let path = dir.join("data.trig");
    let mut data = String::from("@prefix : <urn:> .\n");
    for i in 0..48 {
        let y = if skew { 0 } else { i };
        data += &format!(":x{i} :p :y{y} . :y{y} :q :z{i} .\n");
    }
    data += ":a :e :b . :b :e :c . :c :e :d . :d :e :f . :f :e :h . :a :title \"alpha\" . :a :same :a . :b :same :c . :g { :a :e :b . :d :e :a }";
    fs::write(&path, &data).unwrap();
    Source {
        path,
        document_id: "input".into(),
        format: "trig".into(),
        base_iri: None,
        expected_sha256: format!("{:x}", Sha256::digest(&data)),
    }
}
fn engine(skew: bool) -> OntologyEngine {
    let temp = tempfile::tempdir().unwrap();
    OntologyEngine::build(&[source(temp.path(), skew)], "no-rules-v1", &[])
        .unwrap()
        .0
}
fn answer(a: &Answer<'_, '_>) -> Value {
    let mut bytes = vec![];
    write_answer(a, &mut bytes).unwrap();
    serde_json::from_slice(&bytes).unwrap()
}
fn bag(mut v: Value) -> Value {
    if let Some(rows) = v["results"]["bindings"].as_array_mut() {
        rows.sort_by_key(|r| r.to_string());
    }
    v
}
#[test]
fn bounded_subject_overlap_quotes_the_full_correlated_slice() {
    for (width, named_duplicate) in [(2048, false), (256, true)] {
        let temp = tempfile::tempdir().unwrap();
        let path = temp.path().join("overlap.trig");
        let mut data = String::from("@prefix : <urn:> .\n");
        let hits = width / 4;
        for i in 0..width {
            writeln!(data, ":s{i:05} :p :a .").unwrap();
            if i % 4 == 0 {
                writeln!(data, ":s{i:05} :q :b .").unwrap();
            }
        }
        for i in width..2 * width - hits {
            writeln!(data, ":s{i:05} :q :b .").unwrap();
        }
        if named_duplicate {
            data += ":g { :s00000 :p :a }";
        }
        fs::write(&path, &data).unwrap();
        let engine = OntologyEngine::build(
            &[Source {
                path,
                document_id: "overlap".into(),
                format: "trig".into(),
                base_iri: None,
                expected_sha256: format!("{:x}", Sha256::digest(&data)),
            }],
            "no-rules-v1",
            &[],
        )
        .unwrap()
        .0;
        let task = query(
            &engine,
            "SELECT ?s WHERE { ?s <urn:p> <urn:a>; <urn:q> <urn:b> }",
            Closure,
        )
        .unwrap();
        let bind = &task.estimate().bind;
        let estimate = bind.steps[0].last().unwrap().sample.unwrap();
        let limits = if named_duplicate {
            assert_eq!(estimate.probes, 32);
            BIG
        } else {
            assert_eq!(estimate.probes, width as u64);
            assert_eq!(estimate.total_width, hits as u64);
            assert_eq!(bind.estimated_bytes, hits as u64 * 4);
            let hash = task.estimate().hash.as_ref().unwrap();
            let wide = Governor::new(BIG.bytes);
            let reference = task.execute(&wide, BIG).unwrap();
            assert_eq!(reference.choice(), Choice::Hash);
            assert_eq!(reference.usage().work, hash.work);
            assert_eq!(reference.count(), hits as u64);
            drop(reference);
            assert_eq!(wide.live_bytes(), 0);
            let exact = task
                .execute(
                    &wide,
                    Limits {
                        work: hash.work,
                        ..BIG
                    },
                )
                .unwrap();
            assert_eq!(exact.count(), hits as u64);
            Limits {
                bytes: bind.estimated_bytes,
                work: bind.work,
            }
        };
        let pool = Governor::new(limits.bytes);
        let response = task.execute(&pool, limits).unwrap();
        let mut got: Vec<_> = response
            .rows()
            .map(|row| response.prepared().term(row[0]).unwrap())
            .collect();
        got.sort_unstable();
        assert_eq!(
            got,
            (0..width)
                .step_by(4)
                .map(|i| format!("<urn:s{i:05}>"))
                .collect::<Vec<_>>()
        );
        assert_eq!(response.count(), hits as u64);
        let used = response.usage();
        drop(response);
        assert_eq!(pool.live_bytes(), 0);
        if !named_duplicate {
            for tight in [
                Limits {
                    work: used.work - 1,
                    ..limits
                },
                Limits {
                    bytes: limits.bytes - 1,
                    ..limits
                },
            ] {
                assert!(task.execute(&pool, tight).is_err());
                assert_eq!(pool.live_bytes(), 0);
            }
        }
    }
}

#[test]
fn price_and_choose() {
    let e = engine(false);
    let request = query(&e, READ, Closure).unwrap();
    let costs = request.estimate();
    let hash = costs.hash.as_ref().unwrap();
    assert_eq!(costs.probe_bound, 8);
    assert_eq!(costs.bind.steps[0][0].work, 64);
    assert_eq!(costs.bind.work, 64 + 48 * 17 + 48);
    assert_eq!(hash.scratch_bytes, 48 * 24);
    assert_eq!(hash.estimated_bytes, 48 * 28);
    assert_eq!(hash.work, 64 + 48 * 6 + 64 + 48 * 2 + 48);
    assert_eq!(costs.choose(BIG), Ok(Choice::Hash));
    let small = Limits {
        bytes: 48 * 4,
        ..BIG
    };
    assert_eq!(costs.choose(small), Ok(Choice::Bind));
    assert_eq!(
        costs.choose(Limits {
            bytes: 48 * 4 - 1,
            ..BIG
        }),
        Err(Stop::AdmissionBytes)
    );
    assert_eq!(
        costs.choose(Limits {
            work: hash.work - 1,
            ..BIG
        }),
        Err(Stop::AdmissionWork)
    );
    let pool = Governor::new(65536);
    let a = request.execute(&pool, small).unwrap();
    let b = request.execute(&pool, BIG).unwrap();
    assert_eq!((a.count(), b.count()), (48, 48));
    assert_eq!(a.usage().peak_bytes, 192);
    assert_eq!(a.usage().work, costs.bind.work);
    assert!(a.usage().work <= request.envelope(small).unwrap().work_upper.unwrap());
    assert!(b.usage().work <= request.envelope(BIG).unwrap().work_upper.unwrap());
    assert_eq!(b.usage().peak_bytes, 1344);
    assert_eq!(a.choice(), Choice::Bind);
    assert_eq!(b.choice(), Choice::Hash);
    assert!(b.usage().work < a.usage().work);
    assert_eq!(bag(answer(&a)), bag(answer(&b)));
    assert_eq!(
        bag(answer(&b)),
        bag(serde_json::from_slice(&e.query(READ, Closure).unwrap()).unwrap())
    );
    let sliver = query(
        &e,
        "SELECT ?x WHERE { ?x <urn:p> ?y . ?x <urn:p> <urn:y3> }",
        Closure,
    )
    .unwrap();
    let steps = &sliver.estimate().bind.steps[0];
    assert_eq!(steps[0].atom, 1);
    assert_eq!(steps[0].access, Access::Pos);
    assert_eq!(steps[1].access, Access::Spo);
    assert_eq!(sliver.execute(&pool, BIG).unwrap().count(), 1);
    let o = query(&e, "ASK { ?x ?y <urn:z1> }", Closure).unwrap();
    assert_eq!(o.estimate().bind.steps[0][0].access, Access::Osp);
    let scan = query(&e, "ASK { ?x ?y ?z }", Closure).unwrap();
    assert_eq!(scan.estimate().bind.steps[0][0].access, Access::Scan);
    let minimal = Limits { work: 2, bytes: 0 };
    let first = scan.execute(&pool, minimal).unwrap();
    assert_eq!(first.usage().work, 2);
    assert_eq!(first.usage().physical_rows, 1);
    assert_eq!(first.usage().reserved_bytes, 0);
}
#[test]
fn enforce_while_running() {
    let e = engine(true);
    let q = query(&e, READ, Closure).unwrap();
    let pool = Governor::new(BIG.bytes);
    let exact = Limits {
        bytes: 48 * 4,
        work: q.estimate().bind.work,
    };
    let err = q.execute(&pool, exact).err().unwrap();
    assert_eq!(err.reason, Stop::Bytes);
    assert_eq!(err.usage.peak_bytes, 192);
    assert_eq!(pool.live_bytes(), 0);
    let count = query(&e, COUNT, Closure).unwrap();
    let all = count.execute(&pool, Limits { bytes: 0, ..BIG }).unwrap();
    let work = all.usage().work;
    assert_eq!(all.count(), 48 * 48);
    assert_eq!(answer(&all)["results"]["bindings"][0]["n"]["value"], "2304");
    assert!(work > count.estimate().bind.work);
    let at = Limits { bytes: 0, work };
    assert_eq!(count.execute(&pool, at).unwrap().count(), 2304);
    let low = count
        .execute(
            &pool,
            Limits {
                work: work - 1,
                ..at
            },
        )
        .err()
        .unwrap();
    assert_eq!(low.reason, Stop::Work);
    assert_eq!(low.usage.work, work - 1);
    assert_eq!(pool.live_bytes(), 0);
    assert_eq!(count.execute(&pool, BIG).unwrap().count(), 2304);
    assert_eq!(pool.live_bytes(), 0);
}
#[test]
fn recover_output_space() {
    let e = engine(true);
    let q = query(&e, READ, Closure).unwrap();
    let limits = Limits {
        bytes: 9216 + 40,
        ..BIG
    };
    let pool = Governor::new(limits.bytes);
    let envelope = q.envelope(limits).unwrap();
    assert_eq!(envelope.choice, Choice::Hash);
    assert_eq!(envelope.max_rounds, 2);
    // The pool, not the request, constrains the grant. The original
    // attempt fills its entire grant before the smaller result succeeds.
    let result = q.execute(&pool, BIG).unwrap();
    assert_eq!(result.choice(), Choice::Bind);
    assert_eq!(result.retried_from(), Some(Choice::Hash));
    assert_eq!(result.count(), 2304);
    assert_eq!(
        bag(answer(&result)),
        bag(serde_json::from_slice(&e.query(READ, Closure).unwrap()).unwrap())
    );
    let usage = result.usage();
    assert_eq!(usage.rounds, 2);
    assert!(usage.solutions > result.count());
    assert_eq!(usage.peak_bytes, limits.bytes);
    assert_eq!(usage.reserved_bytes, limits.bytes);
    assert_eq!(pool.live_bytes(), limits.bytes);
    assert!(usage.work <= envelope.work_upper.unwrap());
    assert_eq!(q.execute(&pool, BIG).err().unwrap().reason, Stop::Busy);
    drop(result);
    assert_eq!(pool.live_bytes(), 0);
    let exact = Limits {
        work: usage.work,
        ..limits
    };
    assert_eq!(q.execute(&pool, exact).unwrap().count(), 2304);
    let low = q
        .execute(
            &pool,
            Limits {
                work: usage.work - 1,
                ..limits
            },
        )
        .err()
        .unwrap();
    assert_eq!(low.reason, Stop::Work);
    assert_eq!(low.retried_from, Some(Choice::Hash));
    assert_eq!(low.usage.work, usage.work - 1);
    assert_eq!(pool.live_bytes(), 0);
    // No restart if the remaining work cannot even buy the bind estimate.
    let bind_work = query(&e, COUNT, Closure)
        .unwrap()
        .execute(&pool, Limits { bytes: 0, ..BIG })
        .unwrap()
        .usage()
        .work;
    let first = usage.work - bind_work;
    let deny = q
        .execute(
            &pool,
            Limits {
                work: first + q.estimate().bind.work - 1,
                ..limits
            },
        )
        .err()
        .unwrap();
    assert_eq!(
        (deny.reason, deny.retried_from, deny.usage.work),
        (Stop::Bytes, None, first)
    );
    let narrow = q
        .execute(
            &pool,
            Limits {
                bytes: 9215,
                ..limits
            },
        )
        .err()
        .unwrap();
    assert_eq!(
        (narrow.reason, narrow.plan),
        (Stop::Bytes, Some(Choice::Bind))
    );
    assert_eq!(narrow.retried_from, Some(Choice::Hash));
    assert_eq!(narrow.usage.rounds, 2);
    assert_eq!(pool.live_bytes(), 0);

    // Restart resets the slice and discards all partial output, including
    // linked DISTINCT keys. There is no ORDER BY guarantee.
    for (text, bytes, count, choice) in [
        (
            "SELECT ?x WHERE { ?x <urn:p> ?y . ?y <urn:q> ?z . ?x <urn:p> ?w } OFFSET 7 LIMIT 350",
            1400,
            350,
            Choice::Hybrid(0),
        ),
        (
            "SELECT DISTINCT ?x ?z WHERE { ?x <urn:p> ?y . ?y <urn:q> ?z } OFFSET 7 LIMIT 350",
            4500,
            350,
            Choice::Hash,
        ),
    ] {
        let task = query(&e, text, Closure).unwrap();
        let ans = task.execute(&pool, Limits { bytes, ..BIG }).unwrap();
        assert_eq!(ans.retried_from(), Some(choice));
        assert_eq!((ans.count(), ans.rows().count()), (count, count as usize));
        if text.contains("DISTINCT") {
            assert_eq!(
                ans.rows().collect::<std::collections::BTreeSet<_>>().len(),
                count as usize
            );
        }
    }
}

#[test]
fn recover_rule_frontier() {
    let e = engine(true);
    let ruleset: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"r","head":["?x","<urn:seen>","?z"],"body":[["?x","<urn:p>","?y"],["?y","<urn:q>","?z"]]},
        {"rule_id":"s","head":["?x","<urn:known>","?z"],"body":[["?x","<urn:seen>","?z"]]}
    ])).unwrap();
    let task = rules(&e, Asserted, &ruleset).unwrap();
    let rich = Limits {
        bytes: 200_000,
        work: 10_000_000,
    };
    let pool = Governor::new(rich.bytes);
    let all = task.execute(&pool, rich).unwrap();
    assert_eq!(all.count(), 4608);
    let expected: std::collections::BTreeSet<_> = all.facts().collect();
    drop(all);
    let exact = Limits {
        bytes: 4608 * 20 + task.estimate().bind.scratch_bytes,
        ..rich
    };
    let env = task.envelope(exact).unwrap();
    let result = task.execute(&pool, exact).unwrap();
    assert_eq!(result.retried_from(), Some(Choice::Hash));
    assert_eq!(result.choice(), Choice::Bind);
    assert_eq!(result.count(), 4608);
    assert_eq!(
        result.facts().collect::<std::collections::BTreeSet<_>>(),
        expected
    );
    assert!(result.usage().rounds <= env.max_rounds);
    assert!(
        env.work_upper
            .is_none_or(|upper| result.usage().work <= upper)
    );
    drop(result);
    let err = task
        .execute(
            &pool,
            Limits {
                bytes: exact.bytes - 1,
                ..exact
            },
        )
        .err()
        .unwrap();
    assert_eq!(
        (err.reason, err.retried_from),
        (Stop::Bytes, Some(Choice::Hash))
    );
    assert_eq!(pool.live_bytes(), 0);
}

#[test]
fn pool_is_atomic_and_returns_credits() {
    let e = engine(false);
    let q = query(&e, READ, Closure).unwrap();
    let bytes = 192;
    let pool = Governor::new(bytes);
    let barrier = Barrier::new(8);
    let completed = std::thread::scope(|scope| {
        let threads: Vec<_> = (0..8)
            .map(|_| {
                scope.spawn(|| {
                    let result = q.execute(&pool, BIG);
                    barrier.wait();
                    assert_eq!(pool.live_bytes(), bytes);
                    barrier.wait();
                    match result {
                        Ok(a) => {
                            assert_eq!(a.choice(), Choice::Bind);
                            1
                        }
                        Err(err) => {
                            assert_eq!(err.reason, Stop::Busy);
                            0
                        }
                    }
                })
            })
            .collect();
        threads.into_iter().map(|t| t.join().unwrap()).sum::<i32>()
    });
    assert_eq!(completed, 1);
    assert_eq!(pool.live_bytes(), 0);
    assert_eq!(q.execute(&pool, BIG).unwrap().count(), 48);
}
fn program() -> Vec<Rule> {
    serde_json::from_value(json!([
        {"rule_id":"direct","body":[["?x","<urn:e>","?y"]],"head":["?x","<urn:reach>","?y"]},
        {"rule_id":"transitive","body":[["?y","<urn:e>","?z"],["?x","<urn:reach>","?y"]],"head":["?x","<urn:reach>","?z"]},
        {"rule_id":"title","body":[["?x","<urn:title>","?v"]],"head":["?x","<urn:label>","?v"],"filters":[{"op":"isLiteral","var":"?v"}]},
        {"rule_id":"scoped","body":[["<urn:g>","?x","<urn:e>","?v"]],"head":["<urn:g>","?x","<urn:edge>","?v"]}
    ])).unwrap()
}

#[test]
fn local_head_ids_skip_only_pack_deduplication() {
    let engine = engine(false);
    let program: Vec<Rule> = [
        vec!["<urn:a>", "<urn:e>", "<urn:b>"],
        vec!["<urn:g>", "<urn:a>", "<urn:e>", "<urn:b>"],
        vec!["<urn:newGraph>", "<urn:a>", "<urn:e>", "<urn:b>"],
        vec!["<urn:newSubject>", "<urn:e>", "<urn:b>"],
        vec!["<urn:a>", "<urn:e>", "<urn:newObject>"],
        vec!["<urn:newGraph>", "<urn:a>", "<urn:e>", "<urn:b>"],
    ]
    .into_iter()
    .enumerate()
    .map(|(i, head)| {
        serde_json::from_value(json!({
            "rule_id":format!("r{i}"),
            "head":head,
            "body":[["<urn:a>","<urn:title>","\"alpha\""]]
        }))
        .unwrap()
    })
    .collect();
    let task = rules(&engine, Closure, &program).unwrap();
    let pool = Governor::new(BIG.bytes);
    let result = task.execute(&pool, BIG).unwrap();
    assert_eq!(
        answer(&result),
        json!([
            ["<urn:newGraph>", "<urn:a>", "<urn:e>", "<urn:b>"],
            [null, "<urn:newSubject>", "<urn:e>", "<urn:b>"],
            [null, "<urn:a>", "<urn:e>", "<urn:newObject>"]
        ])
    );
    // Each body is a keyed lookup. Only heads with IDs in the Pack
    // dictionary (including the physical default graph) probe the Pack.
    assert_eq!(result.usage().intervals, 8);
}

#[test]
fn unordered_rule_heads_dedup_indexed_blocks_and_keep_the_tight_scan() {
    const HEADS: usize = 256;
    let label = |i: usize| {
        let id = if i % 2 == 1 { HEADS - i / 2 } else { i / 2 };
        format!("<urn:head:n{id:03}>")
    };
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("unordered-cycle.ttl");
    let mut data = String::new();
    for i in 0..HEADS {
        writeln!(data, "{} <urn:step> {} .", label(i), label(i + 1)).unwrap();
    }
    // The last row reaches the first derived key again after a full block.
    writeln!(data, "{} <urn:step> {} .", label(HEADS), label(1)).unwrap();
    fs::write(&path, &data).unwrap();
    let e = OntologyEngine::build(
        &[Source {
            path,
            document_id: "unordered-cycle".into(),
            format: "turtle".into(),
            base_iri: None,
            expected_sha256: format!("{:x}", Sha256::digest(&data)),
        }],
        "no-rules-v1",
        &[],
    )
    .unwrap()
    .0;
    let root = label(0);
    let program: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"seed","head":[root,"<urn:reach>","?v"],"body":[[root,"<urn:step>","?v"]]},
        {"rule_id":"walk","head":[root,"<urn:reach>","?v"],"body":[[root,"<urn:reach>","?u"],["?u","<urn:step>","?v"]]}
    ])).unwrap();
    let task = rules(&e, Closure, &program).unwrap();
    assert_eq!(task.estimate().bind.scratch_bytes, 4);
    let bytes = 4 + 20 * HEADS as u64;
    let ample = Limits {
        bytes,
        work: u64::MAX,
    };
    let scan_limit = Limits {
        bytes,
        work: 40_000,
    };
    let pool = Governor::new(bytes);
    let verify = |limits| {
        let result = task.execute(&pool, limits).unwrap();
        assert_eq!(result.count(), HEADS as u64);
        assert_eq!(result.usage().peak_bytes, bytes);
        for (i, [_, s, p, o]) in result.facts().enumerate() {
            assert_eq!(result.prepared().term(s), Some(root.as_str()));
            assert_eq!(result.prepared().term(p), Some("<urn:reach>"));
            assert_eq!(result.prepared().term(o), Some(label(i + 1).as_str()));
        }
        result.usage().work
    };
    let indexed = verify(ample);
    let scan = verify(scan_limit);
    assert!(scan < 40_000 && 40_000 < indexed);
    assert!(indexed <= task.envelope(ample).unwrap().work_upper.unwrap());
    for work in indexed - 4..=indexed + 8 {
        verify(Limits { work, ..ample });
    }
    assert_eq!(
        verify(Limits {
            work: scan,
            ..scan_limit
        }),
        scan
    );
    assert_eq!(
        task.execute(
            &pool,
            Limits {
                work: scan - 1,
                ..scan_limit
            }
        )
        .err()
        .unwrap()
        .reason,
        Stop::Work
    );
    assert_eq!(pool.live_bytes(), 0);
}

#[test]
fn multi_bucket_rule_heads_preserve_rows_at_bitmap_migration() {
    let root = "<urn:bitmap:root>";
    let reach = "<urn:bitmap:reach>";
    let seed = "<urn:bitmap:seed>";
    let edge = "<urn:bitmap:edge>";
    let node = |i| format!("<urn:bitmap:n{i:03}>");
    let spare = |i| format!("<urn:bitmap:z{i:03}>");
    let program: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"seed","head":[root,reach,"?v"],"body":[[root,seed,"?v"]]},
        {"rule_id":"walk","head":[root,reach,"?v"],"body":[[root,reach,"?u"],["?u",edge,"?v"]]}
    ]))
    .unwrap();
    let temp = tempfile::tempdir().unwrap();
    for (links, padding) in [(5, 0), (59, 256), (60, 256), (61, 256)] {
        let mut data = format!("{root} {seed} {} .\n", node(0));
        for i in 0..3 {
            writeln!(data, "{root} {seed} {} .", spare(i)).unwrap();
        }
        for i in 0..links {
            writeln!(data, "{} {edge} {} .", node(i), node(i + 1)).unwrap();
        }
        writeln!(data, "{} {edge} {} .", node(links), node(0)).unwrap();
        for i in 0..padding {
            writeln!(data, "{root} <urn:bitmap:padding> <urn:bitmap:pad{i:03}> .").unwrap();
        }
        let path = temp.path().join("multi-bucket.ttl");
        fs::write(&path, &data).unwrap();
        let e = OntologyEngine::build(
            &[Source {
                path,
                document_id: "multi-bucket".into(),
                format: "turtle".into(),
                base_iri: None,
                expected_sha256: format!("{:x}", Sha256::digest(&data)),
            }],
            "no-rules-v1",
            &[],
        )
        .unwrap()
        .0;
        let task = rules(&e, Closure, &program).unwrap();
        assert_eq!(task.estimate().bind.scratch_bytes, 16);
        let rows = 4 + links as u64;
        let bytes = 16 + 20 * rows;
        let ample = Limits {
            bytes,
            work: u64::MAX,
        };
        let pool = Governor::new(bytes);
        let expected: Vec<_> = [node(0)]
            .into_iter()
            .chain((0..3).map(spare))
            .chain((1..=links).map(node))
            .collect();
        let verify = |limits| {
            let answer = task.execute(&pool, limits).unwrap();
            assert_eq!(answer.count(), rows);
            assert_eq!(answer.usage().peak_bytes, bytes);
            let mut facts = answer.facts();
            for object in &expected {
                let [g, s, p, o] = facts.next().unwrap();
                assert_eq!(g, ontokiln_pack::v4::DEFAULT_GRAPH);
                assert_eq!(answer.prepared().term(s), Some(root));
                assert_eq!(answer.prepared().term(p), Some(reach));
                assert_eq!(answer.prepared().term(o), Some(object.as_str()));
            }
            assert!(facts.next().is_none());
            answer.usage().work
        };
        let work = verify(ample);
        assert!(work <= task.envelope(ample).unwrap().work_upper.unwrap());
        assert_eq!(verify(Limits { work, ..ample }), work);
        assert_eq!(
            task.execute(
                &pool,
                Limits {
                    bytes: bytes - 1,
                    ..ample
                }
            )
            .err()
            .unwrap()
            .reason,
            Stop::Bytes
        );
        if links == 60 {
            // The last attempt repeats the first object. The 325 IDs
            // use 11 words, with an installation charge of 11 + 3*64.
            // Give enough for the old scan but too little for migration.
            let before = work - 203;
            let scan = verify(Limits {
                work: before + rows,
                ..ample
            });
            assert!(before < scan && scan < work);
            assert_eq!(
                verify(Limits {
                    work: scan,
                    ..ample
                }),
                scan
            );
            assert_eq!(
                task.execute(
                    &pool,
                    Limits {
                        work: scan - 1,
                        ..ample
                    }
                )
                .err()
                .unwrap()
                .reason,
                Stop::Work
            );
        }
        assert_eq!(pool.live_bytes(), 0);
    }
}

#[test]
fn different_rule_head_prefixes_do_not_merge_objects() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("different-prefixes.ttl");
    let data = "<urn:a> <urn:e> <urn:b> .";
    fs::write(&path, data).unwrap();
    let e = OntologyEngine::build(
        &[Source {
            path,
            document_id: "different-prefixes".into(),
            format: "turtle".into(),
            base_iri: None,
            expected_sha256: format!("{:x}", Sha256::digest(data)),
        }],
        "no-rules-v1",
        &[],
    )
    .unwrap()
    .0;
    let program: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"default","head":["<urn:a>","<urn:mark>","?v"],"body":[["<urn:a>","<urn:e>","?v"]]},
        {"rule_id":"named","head":["<urn:g>","<urn:a>","<urn:mark>","?v"],"body":[["<urn:a>","<urn:e>","?v"]]}
    ]))
    .unwrap();
    let task = rules(&e, Closure, &program).unwrap();
    let pool = Governor::new(BIG.bytes);
    let result = task.execute(&pool, BIG).unwrap();
    assert_eq!(result.count(), 2);
    let graphs: Vec<_> = result
        .facts()
        .map(|[g, s, p, o]| {
            assert_eq!(result.prepared().term(s), Some("<urn:a>"));
            assert_eq!(result.prepared().term(p), Some("<urn:mark>"));
            assert_eq!(result.prepared().term(o), Some("<urn:b>"));
            result.prepared().term(g)
        })
        .collect();
    assert_eq!(graphs, [None, Some("<urn:g>")]);
}

#[test]
fn rule_head_maximum_keeps_out_of_order_facts_and_checks_equal_keys() {
    let e = engine(false);
    let program: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"seed","head":["<urn:a>","<urn:walk>","?v"],
         "body":[["<urn:a>","<urn:e>","?v"]]},
        {"rule_id":"advance","head":["<urn:a>","<urn:walk>","?v"],
         "body":[["<urn:a>","<urn:walk>","?u"],["?u","<urn:e>","?v"]]},
        {"rule_id":"backfill","head":["<urn:a>","<urn:walk>","<urn:a>"],
         "body":[["<urn:a>","<urn:walk>","<urn:c>"]]},
        {"rule_id":"duplicate","head":["<urn:a>","<urn:walk>","?v"],
         "body":[["<urn:a>","<urn:walk>","?v"]]}
    ]))
    .unwrap();
    let task = rules(&e, Asserted, &program).unwrap();
    let bytes = task.estimate().bind.scratch_bytes + 6 * 20;
    let limits = Limits { bytes, ..BIG };
    let pool = Governor::new(limits.bytes);
    let result = task.execute(&pool, limits).unwrap();
    let expected = json!(
        ["b", "c", "d", "a", "f", "h"]
            .map(|term| { json!([null, "<urn:a>", "<urn:walk>", format!("<urn:{term}>")]) })
    );
    assert_eq!(answer(&result), expected);
    let usage = result.usage();
    assert_eq!(usage.peak_bytes, bytes);
    assert!(usage.delta_visits > 6);
    drop(result);
    let exact = Limits {
        work: usage.work,
        ..limits
    };
    assert_eq!(answer(&task.execute(&pool, exact).unwrap()), expected);
    for (limits, stop) in [
        (
            Limits {
                bytes: bytes - 1,
                ..BIG
            },
            Stop::Bytes,
        ),
        (
            Limits {
                work: exact.work - 1,
                ..exact
            },
            Stop::Work,
        ),
    ] {
        let error = task.execute(&pool, limits).err().unwrap();
        assert_eq!(error.reason, stop);
        assert!(error.usage.work <= limits.work);
        assert_eq!(pool.live_bytes(), 0);
    }
}

#[test]
fn rule_head_prefix_search_keeps_duplicates_out_of_the_closure() {
    let mut expected: Vec<_> = (0..64).map(|i| format!("<urn:r{i:03}>")).collect();
    expected.extend((0..=40).map(|i| format!("<urn:q{i:03}>")));
    expected.push("<urn:p000>".into());
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("chain.ttl");
    let mut text = format!("<urn:root> <urn:edge> {} .\n", expected[0]);
    for pair in expected.windows(2) {
        writeln!(text, "{} <urn:edge> {} .", pair[0], pair[1]).unwrap();
    }
    // The first back edge lands in the sorted prefix after the second run
    // has grown. The second back edge is seen after a third run starts.
    text.push_str("<urn:q039> <urn:edge> <urn:r040> .\n<urn:p000> <urn:edge> <urn:q037> .");
    fs::write(&path, &text).unwrap();
    let (engine, _) = OntologyEngine::build(
        &[Source {
            path,
            document_id: "head-order".into(),
            format: "turtle".into(),
            base_iri: None,
            expected_sha256: format!("{:x}", Sha256::digest(&text)),
        }],
        "no-rules-v1",
        &[],
    )
    .unwrap();
    let program: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"seed","head":["<urn:root>","<urn:reach>","?v"],"body":[["<urn:root>","<urn:edge>","?v"]]},
        {"rule_id":"walk","head":["<urn:root>","<urn:reach>","?v"],"body":[["<urn:root>","<urn:reach>","?u"],["?u","<urn:edge>","?v"]]}
    ]))
    .unwrap();
    let task = rules(&engine, Closure, &program).unwrap();
    assert_eq!(task.estimate().bind.scratch_bytes, 4);
    let pool = Governor::new(BIG.bytes);
    let result = task.execute(&pool, BIG).unwrap();
    let expected = Value::Array(
        expected
            .iter()
            .map(|node| json!([null, "<urn:root>", "<urn:reach>", node]))
            .collect(),
    );
    assert_eq!(answer(&result), expected);
    let usage = result.usage();
    drop(result);
    let exact = Limits {
        bytes: usage.peak_bytes,
        work: usage.work,
    };
    assert_eq!(answer(&task.execute(&pool, exact).unwrap()), expected);
    assert_eq!(
        task.execute(
            &pool,
            Limits {
                work: exact.work - 1,
                ..exact
            }
        )
        .err()
        .unwrap()
        .reason,
        Stop::Work
    );
    assert_eq!(pool.live_bytes(), 0);
}

#[test]
fn recursive_envelope_covers_branching_and_multiple_pivots() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("branch.ttl");
    let data = concat!(
        "@prefix : <urn:> .\n",
        ":a :edge :b, :c .\n",
        ":b :edge :d, :e .\n",
        ":c :edge :d .\n",
        ":e :edge :f .\n",
    );
    fs::write(&path, data).unwrap();
    let source = Source {
        path,
        document_id: "branch".into(),
        format: "turtle".into(),
        base_iri: None,
        expected_sha256: format!("{:x}", Sha256::digest(data)),
    };
    let (engine, _) = OntologyEngine::build(&[source], "no-rules-v1", &[]).unwrap();
    let program: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"seed","head":["<urn:a>","<urn:reach>","?v"],
            "body":[["<urn:a>","<urn:edge>","?v"]]},
        {"rule_id":"walk","head":["<urn:a>","<urn:reach>","?v"],
            "body":[["<urn:a>","<urn:reach>","?u"],["?u","<urn:edge>","?v"]]},
        {"rule_id":"pair","head":["<urn:a>","<urn:pair>","<urn:hit>"],
            "body":[["<urn:a>","<urn:reach>","?u"],["<urn:a>","<urn:reach>","?v"],
                    ["?u","<urn:edge>","?v"]]}
    ]))
    .unwrap();
    let task = rules(&engine, Closure, &program).unwrap();
    let limits = Limits {
        bytes: task.estimate().bind.scratch_bytes + 20 * 6,
        ..BIG
    };
    let pool = Governor::new(limits.bytes);
    let envelope = task.envelope(limits).unwrap();
    assert_eq!(envelope.choice, Choice::Bind);
    assert_eq!(envelope.max_rounds, 7);
    let upper = envelope.work_upper.unwrap();
    assert!(upper < 15_000, "frontier upper bound {upper}");
    let result = task.execute(&pool, limits).unwrap();
    let mut actual: Vec<_> = result
        .facts()
        .map(|[g, s, p, o]| {
            assert_eq!(g, ontokiln_pack::v4::DEFAULT_GRAPH);
            assert_eq!(task.term(s), Some("<urn:a>"));
            (task.term(p).unwrap(), task.term(o).unwrap())
        })
        .collect();
    actual.sort_unstable();
    assert_eq!(
        actual,
        [
            ("<urn:pair>", "<urn:hit>"),
            ("<urn:reach>", "<urn:b>"),
            ("<urn:reach>", "<urn:c>"),
            ("<urn:reach>", "<urn:d>"),
            ("<urn:reach>", "<urn:e>"),
            ("<urn:reach>", "<urn:f>"),
        ]
    );
    let usage = result.usage();
    assert_eq!(usage.rounds, 4);
    assert!(usage.work <= upper);
    drop(result);
    for (work, bytes, expected) in [
        (usage.work, limits.bytes, None),
        (usage.work - 1, limits.bytes, Some(Stop::Work)),
        (limits.work, limits.bytes - 1, Some(Stop::Bytes)),
    ] {
        let cap = Limits { work, bytes };
        let bound = task.envelope(cap).unwrap().work_upper.unwrap();
        let (stop, spent) = match task.execute(&pool, cap) {
            Ok(answer) => (None, answer.usage().work),
            Err(error) => (Some(error.reason), error.usage.work),
        };
        assert_eq!(stop, expected);
        assert!(spent <= work && spent <= bound);
        assert_eq!(pool.live_bytes(), 0);
    }
}

#[test]
fn recursive_envelope_accounts_for_repeated_pivot_keys() {
    const WIDTH: usize = 128;
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("pivot.trig");
    let mut data = String::from("@prefix : <urn:> .\n:other :out :marker .\n");
    for i in 0..WIDTH {
        writeln!(data, ":g{i:03} {{ :root :seed :hub . }}").unwrap();
        writeln!(data, ":hub :edge :v{i:03} .").unwrap();
    }
    fs::write(&path, &data).unwrap();
    let source = Source {
        path,
        document_id: "pivot".into(),
        format: "trig".into(),
        base_iri: None,
        expected_sha256: format!("{:x}", Sha256::digest(&data)),
    };
    let (engine, _) = OntologyEngine::build(&[source], "no-rules-v1", &[]).unwrap();
    let program: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"seed","head":["?g","<urn:root>","<urn:trigger>","?k"],
            "body":[["?g","<urn:root>","<urn:seed>","?k"]]},
        {"rule_id":"walk","head":["<urn:root>","<urn:out>","?v"],
            "body":[["?g","<urn:root>","<urn:trigger>","?k"],["?k","<urn:edge>","?v"]]}
    ]))
    .unwrap();
    let task = rules(&engine, Closure, &program).unwrap();
    let bind = &task.estimate().bind;
    assert_eq!(bind.steps[1][0].atom, 0);
    assert_ne!(bind.steps[1][1].access, Access::Scan);
    let wide = Limits {
        bytes: bind.scratch_bytes + 40 * WIDTH as u64,
        work: u64::MAX,
    };
    let envelope = task.envelope(wide).unwrap();
    assert_eq!(envelope.choice, Choice::Bind);
    let pool = Governor::new(wide.bytes);
    let result = task.execute(&pool, wide).unwrap();
    let mut actual = std::collections::BTreeSet::new();
    for [g, s, p, o] in result.facts() {
        assert_eq!(task.term(s), Some("<urn:root>"));
        assert!(actual.insert((task.term(g), task.term(p).unwrap(), task.term(o).unwrap())));
    }
    let graphs: Vec<_> = (0..WIDTH).map(|i| format!("<urn:g{i:03}>")).collect();
    let values: Vec<_> = (0..WIDTH).map(|i| format!("<urn:v{i:03}>")).collect();
    let expected: std::collections::BTreeSet<_> = graphs
        .iter()
        .map(|g| (Some(g.as_str()), "<urn:trigger>", "<urn:hub>"))
        .chain(values.iter().map(|v| (None, "<urn:out>", v.as_str())))
        .collect();
    assert_eq!(actual, expected);
    let usage = result.usage();
    assert!(usage.physical_rows >= (WIDTH * WIDTH) as u64);
    assert!(
        usage.work <= envelope.work_upper.unwrap(),
        "repeated lookup keys underquoted"
    );
    drop(result);
    let exact = Limits {
        work: usage.work,
        ..wide
    };
    assert_eq!(
        task.execute(&pool, exact).unwrap().count(),
        2 * WIDTH as u64
    );
    assert_eq!(
        task.execute(
            &pool,
            Limits {
                work: exact.work - 1,
                ..exact
            }
        )
        .err()
        .unwrap()
        .reason,
        Stop::Work,
    );
    assert_eq!(pool.live_bytes(), 0);
}

#[test]
fn rules_reach_verified_closure_or_publish_nothing() {
    let e = engine(false);
    let pool = Governor::new(131072);
    let p = program();
    let r = rules(&e, Asserted, &p).unwrap();
    assert!(r.estimate().recursive);
    let a = r.execute(&pool, BIG).unwrap();
    assert_eq!(a.count(), 18);
    assert!(a.usage().rounds >= 3 && a.usage().delta_visits > 0);
    let mut actual = answer(&a).as_array().unwrap().clone();
    actual.sort_by_key(|row| row.to_string());
    assert!(actual.contains(&json!([null, "<urn:a>", "<urn:reach>", "<urn:d>"])));
    let dir = tempfile::tempdir().unwrap();
    let full = OntologyEngine::build(&[source(dir.path(), false)], "datalog-v1", &p)
        .unwrap()
        .0;
    let pack = full.pack();
    let mut expected: Vec<_> = pack
        .matching(None, None, None, None, Inferred)
        .map(|(_, [g, s, p, o])| json!([pack.term(g), pack.term(s), pack.term(p), pack.term(o)]))
        .collect();
    expected.sort_by_key(|row| row.to_string());
    assert_eq!(actual, expected);
    let closed = rules(&full, Closure, &p).unwrap();
    assert_eq!(closed.execute(&pool, BIG).unwrap().count(), 0);
    let scratch = closed.estimate().bind.scratch_bytes;
    let scratch_only = closed
        .execute(
            &pool,
            Limits {
                bytes: scratch,
                ..BIG
            },
        )
        .unwrap();
    assert_eq!(
        (scratch_only.choice(), scratch_only.count()),
        (Choice::Bind, 0)
    );
    assert_eq!(scratch_only.usage().peak_bytes, scratch);
    assert_eq!(scratch_only.usage().reserved_bytes, scratch);
    drop(scratch_only);
    let limit = Limits {
        bytes: a.usage().peak_bytes,
        work: a.usage().work,
    };
    let envelope = r.envelope(limit).unwrap();
    assert_eq!(envelope.max_rounds, 19);
    assert!(a.usage().work <= envelope.work_upper.unwrap());
    drop(a);
    assert_eq!(r.execute(&pool, limit).unwrap().count(), 18);
    assert_eq!(
        r.execute(
            &pool,
            Limits {
                bytes: limit.bytes - 1,
                ..limit
            }
        )
        .err()
        .unwrap()
        .reason,
        Stop::Bytes
    );
    assert_eq!(
        r.execute(
            &pool,
            Limits {
                work: limit.work - 1,
                ..limit
            }
        )
        .err()
        .unwrap()
        .reason,
        Stop::Work
    );
    assert_eq!(pool.live_bytes(), 0);
    assert!(e.pack().term_id("<urn:reach>").is_none());
    for view in [Asserted, Closure, Inferred] {
        let text = "SELECT ?x ?o WHERE { ?x <urn:reach> ?o }";
        let t = query(&full, text, view).unwrap();
        let a = t.execute(&pool, BIG).unwrap();
        assert_eq!(
            bag(answer(&a)),
            bag(serde_json::from_slice(&full.query(text, view).unwrap()).unwrap())
        );
    }
}
#[test]
fn governed_results_preserve_rdf_and_fail_closed() {
    let e = engine(false);
    let pool = Governor::new(BIG.bytes);
    for text in [
        "SELECT ?x WHERE { ?x <urn:same> ?x }",
        "SELECT DISTINCT ?x WHERE { ?x ?p ?o }",
        "SELECT ?x ?missing WHERE { ?x <urn:e> ?y }",
        "SELECT ?x ?v WHERE { ?x <urn:title> ?v }",
        "SELECT ?g ?x ?y WHERE { GRAPH ?g { ?x <urn:e> ?y } }",
        "SELECT ?x WHERE { GRAPH <urn:g> { ?x <urn:e> ?y } . ?y <urn:e> ?z }",
        "ASK { <urn:a> <urn:e> <urn:z> }",
        "SELECT ?x WHERE { ?x <urn:e> ?y } LIMIT 0",
        "SELECT ?x WHERE { <urn:a> <urn:e> ?x } LIMIT 1",
    ] {
        let t = query(&e, text, Closure).unwrap();
        let a = t.execute(&pool, BIG).unwrap();
        assert_eq!(
            bag(answer(&a)),
            bag(serde_json::from_slice(&e.query(text, Closure).unwrap()).unwrap()),
            "{text}"
        );
    }
    for text in [
        "SELECT ?x WHERE { ?x <urn:e>+ ?y }",
        "ASK { SERVICE <urn:x> { ?a ?b ?c } }",
        "ASK FROM <urn:x> { ?x ?y ?z }",
        "SELECT DISTINCT ?x WHERE { ?x ?p ?o } ORDER BY ?x",
    ] {
        assert!(query(&e, text, Closure).is_err());
    }
}
#[test]
fn cli_shows_choices_and_no_partial_output() {
    let dir = tempfile::tempdir().unwrap();
    let pack = dir.path().join("input.pack");
    engine(true).save_pack(&pack).unwrap();
    let path = dir.path().join("read.rq");
    fs::write(&path, READ).unwrap();
    let run = |args: &[&str]| {
        Command::new(env!("CARGO_BIN_EXE_ontokiln"))
            .arg("query")
            .arg("--pack")
            .arg(&pack)
            .args(args)
            .output()
            .unwrap()
    };
    let rq = path.to_str().unwrap();
    let estimate = run(&["--query", rq, "--estimate"]);
    assert!(estimate.status.success(), "{:?}", estimate.stderr);
    let report: Value = serde_json::from_slice(&estimate.stdout).unwrap();
    assert_eq!(report["selected"], "hash");
    for bytes in ["9216", "9215"] {
        let output = run(&[
            "--query",
            rq,
            "--max-work",
            "100000",
            "--max-memory-bytes",
            bytes,
        ]);
        let diag: Value = serde_json::from_slice(&output.stderr).unwrap();
        if bytes == "9216" {
            assert!(output.status.success());
            assert_eq!(diag["selected"], "bind");
            assert_eq!(diag["retried_from"], "hash");
            let rows: Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(rows["results"]["bindings"].as_array().unwrap().len(), 2304);
        } else {
            assert!(!output.status.success() && output.stdout.is_empty());
            assert_eq!(diag["error"]["retried_from"], "hash");
            assert_eq!(diag["error"]["reason"], "bytes");
        }
    }
    for args in [
        &[
            "--query",
            rq,
            "--max-work",
            "100000",
            "--max-memory-bytes",
            "192",
        ][..],
        &["--query", rq, "--max-work", "100000"],
        &["--query", rq, "--estimate", "--max-rows", "1"],
    ] {
        let failure = run(args);
        assert!(!failure.status.success() && failure.stdout.is_empty());
    }
    fs::write(
        &path,
        "SELECT (COUNT(*) AS ?n) WHERE { ?x <urn:p> ?y . ?y <urn:q> ?z . ?x <urn:p> ?w }",
    )
    .unwrap();
    let execute = |opt| {
        run(&[
            "--query",
            rq,
            "--max-work",
            "100000",
            "--max-memory-bytes",
            "1152",
            opt,
        ])
    };
    let quote = execute("--estimate");
    let actual = execute("--analyze");
    assert!(quote.status.success() && actual.status.success());
    let a: Value = serde_json::from_slice(&quote.stdout).unwrap();
    let b: Value = serde_json::from_slice(&actual.stderr).unwrap();
    assert_eq!(a["selected"], json!({"hybrid":0}));
    assert_eq!(a["selected"], b["selected"]);
    assert_eq!(a["forecast"]["hybrid"][0]["scratch_bytes"], 1152);
    assert_eq!(b["usage"]["peak_bytes"], 1152);
    let rows: Value = serde_json::from_slice(&actual.stdout).unwrap();
    assert_eq!(rows["results"]["bindings"][0]["n"]["value"], "2304");
    let path = dir.path().join("rules.json");
    fs::write(&path, serde_json::to_vec(&program()).unwrap()).unwrap();
    let result = run(&[
        "--infer",
        path.to_str().unwrap(),
        "--max-work",
        "100000",
        "--max-memory-bytes",
        "4096",
    ]);
    assert!(result.status.success(), "{:?}", result.stderr);
    assert_eq!(
        serde_json::from_slice::<Vec<Value>>(&result.stdout)
            .unwrap()
            .len(),
        18
    );
}

#[test]
fn triple_objects_keep_their_kind_in_results_and_rules() {
    let dir = tempfile::tempdir().unwrap();
    let data = r#"@prefix : <urn:> . :a :p <<( :s :r :o )>>, :i, "label"@en .
        :a :repeat :r0, :r1, :r2, :r3, :r4, :r5 ."#;
    let path = dir.path().join("terms.ttl");
    fs::write(&path, data).unwrap();
    let src = Source {
        path,
        document_id: "terms".into(),
        format: "turtle".into(),
        base_iri: None,
        expected_sha256: format!("{:x}", Sha256::digest(data)),
    };
    let e = OntologyEngine::build(&[src], "no-rules-v1", &[]).unwrap().0;
    let pool = Governor::new(BIG.bytes);
    let program: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"iri","body":[["?x","<urn:p>","?v"]],"head":["?x","<urn:iri>","?v"],
        "filters":[{"op":"isIRI","var":"?v"}]},
        {"rule_id":"resource","body":[["?x","<urn:p>","?v"]],"head":["?x","<urn:resource>","?v"],
        "filters":[{"op":"isResource","var":"?v"}]}
    ]))
    .unwrap();
    let prepared = rules(&e, Closure, &program).unwrap();
    let a = prepared.execute(&pool, BIG).unwrap();
    assert_eq!(a.count(), 2);
    assert!(a.facts().all(|q| prepared.term(q[3]) == Some("<urn:i>")));
    drop(a);

    let text = "SELECT ?v WHERE { <urn:a> <urn:p> ?v }";
    let q = query(&e, text, Closure).unwrap();
    let a = q.execute(&pool, BIG).unwrap();
    let expected = bag(serde_json::from_slice(&e.query(text, Closure).unwrap()).unwrap());
    assert!(
        expected["results"]["bindings"]
            .as_array()
            .unwrap()
            .iter()
            .any(|r| r["v"]["type"] == "triple")
    );
    assert_eq!(bag(answer(&a)), expected);

    // Force the RDF 1.2 triple term through the grouped writer too.
    let repeated = "SELECT ?v WHERE { <urn:a> <urn:p> ?v . <urn:a> <urn:repeat> ?r }";
    let q = query(&e, repeated, Closure).unwrap();
    let repeated_answer = q.execute(&pool, BIG).unwrap();
    assert!(repeated_answer.grouped_rows().is_some());
    assert_eq!(
        bag(answer(&repeated_answer)),
        bag(serde_json::from_slice(&e.query(repeated, Closure).unwrap()).unwrap())
    );
}

fn compare_read(e: &OntologyEngine, text: &str, limits: Limits) -> Usage {
    let p = query(e, text, Closure).unwrap();
    let pool = Governor::new(limits.bytes);
    let a = p.execute(&pool, limits).unwrap();
    let expected = bag(serde_json::from_slice(&e.query(text, Closure).unwrap()).unwrap());
    assert_eq!(bag(answer(&a)), expected, "{text}");
    let u = a.usage();
    let bounds = p.envelope(limits).unwrap();
    assert_eq!(u.reserved_bytes, bounds.reservation);
    assert!(u.peak_bytes <= u.reserved_bytes && u.reserved_bytes <= limits.bytes);
    assert!(u.work <= limits.work && bounds.work_upper.is_none_or(|max| u.work <= max));
    drop(a);
    assert_eq!(pool.live_bytes(), 0);
    u
}

#[test]
fn skewed_connections_and_optional_complete_at_their_quote() {
    let temp = tempfile::tempdir().unwrap();
    let path = temp.path().join("orders.ttl");
    let mut data = String::new();
    let mut hot = Vec::new();
    let mut cold = Vec::new();
    let mut optional = Vec::new();
    for i in 0usize..4800 {
        let order = format!("urn:order/{i}");
        let customer = format!("urn:cust/{i}");
        let region = if i < 4000 { "hot" } else { "cold" };
        writeln!(data, "<{order}> <urn:customer> <{customer}> .").unwrap();
        writeln!(data, "<{customer}> <urn:region> <urn:{region}> .").unwrap();
        let retail = i < 800 || (i - 800).is_multiple_of(11);
        if retail {
            writeln!(data, "<{customer}> <urn:segment> <urn:retail> .").unwrap();
            let related = if i < 4000 { &mut hot } else { &mut cold };
            related.push((order.clone(), None));
        }
        if i.is_multiple_of(7) {
            let tag = format!("urn:tag/{}", i % 3);
            writeln!(data, "<{customer}> <urn:tag> <{tag}> .").unwrap();
            if retail {
                optional.push((order.clone(), Some(tag)));
            }
            if i.is_multiple_of(5) {
                writeln!(data, "<{customer}> <urn:tag> <urn:extra> .").unwrap();
                if retail {
                    optional.push((order, Some("urn:extra".into())));
                }
            }
        } else if retail {
            optional.push((order, None));
        }
    }
    fs::write(&path, &data).unwrap();
    let engine = OntologyEngine::build(
        &[Source {
            path,
            document_id: "skewed-orders".into(),
            format: "turtle".into(),
            base_iri: None,
            expected_sha256: format!("{:x}", Sha256::digest(&data)),
        }],
        "no-rules-v1",
        &[],
    )
    .unwrap()
    .0;

    for (text, mut expected) in [
        (
            "SELECT ?o WHERE { ?o <urn:customer> ?c . ?c <urn:region> <urn:hot>; <urn:segment> <urn:retail> . }",
            hot,
        ),
        (
            "SELECT ?o WHERE { ?o <urn:customer> ?c . ?c <urn:region> <urn:cold>; <urn:segment> <urn:retail> . }",
            cold,
        ),
        (
            "SELECT ?o ?t WHERE { ?o <urn:customer> ?c . ?c <urn:segment> <urn:retail> . OPTIONAL { ?c <urn:tag> ?t } }",
            optional,
        ),
    ] {
        expected.sort_unstable();
        let task = query(&engine, text, Asserted).unwrap();
        let forecast = task.estimate();
        for bytes in [65536, 4 * 1024 * 1024] {
            let generous = Limits { bytes, ..BIG };
            let pool = Governor::new(bytes);
            let quote = match forecast.choose(generous).unwrap() {
                Choice::Bind => forecast.bind.work,
                Choice::Hash => forecast.hash.as_ref().unwrap().work,
                Choice::Ordered => forecast.ordered.as_ref().unwrap().work,
                Choice::Hybrid(i) => forecast.hybrid[usize::from(i)].work,
            };
            let exact = task
                .execute(
                    &pool,
                    Limits {
                        work: quote,
                        ..generous
                    },
                )
                .unwrap();
            assert_eq!(exact.usage().work, quote);
            let mut actual: Vec<_> = answer(&exact)["results"]["bindings"]
                .as_array()
                .unwrap()
                .iter()
                .map(|row| {
                    (
                        row["o"]["value"].as_str().unwrap().to_owned(),
                        row["t"]["value"].as_str().map(str::to_owned),
                    )
                })
                .collect();
            actual.sort_unstable();
            assert_eq!(actual, expected);
            drop(exact);
            let error = task
                .execute(
                    &pool,
                    Limits {
                        work: quote - 1,
                        ..generous
                    },
                )
                .err()
                .expect("one unit below actual work must stop without an answer");
            assert!(matches!(error.reason, Stop::AdmissionWork | Stop::Work));
            assert!(error.usage.work < quote);
            assert_eq!(pool.live_bytes(), 0);
        }
    }
}

#[test]
fn optional_preserves_left_bags() {
    let e = engine(false);
    let empty = "SELECT ?x ?z WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:empty> ?z } }";
    let u = compare_read(&e, empty, BIG);
    assert_eq!(
        (u.optional_probes, u.optional_misses, u.solutions),
        (48, 48, 48)
    );
    assert_eq!(u.peak_bytes, 384);
    let complete = "SELECT ?x ?z WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z } }";
    let p = query(&e, complete, Closure).unwrap();
    assert_eq!(p.estimate().bind.steps[0][1].optional_until, Some(2));
    assert_eq!(p.estimate().choose(BIG), Ok(Choice::Hash));
    for bytes in [384, BIG.bytes] {
        let u = compare_read(&e, complete, Limits { bytes, ..BIG });
        assert_eq!(
            (u.optional_probes, u.optional_misses, u.solutions),
            (48, 0, 48)
        );
    }
    let skipped = compare_read(
        &e,
        "SELECT ?z WHERE { <urn:a> <urn:e> ?y OPTIONAL { ?y <urn:e> ?z } } OFFSET 1",
        BIG,
    );
    assert_eq!((skipped.solutions, skipped.optional_misses), (1, 0));
    for text in [
        "SELECT ?x ?y ?z WHERE { ?x <urn:e> ?y OPTIONAL { ?y <urn:e> ?z } }",
        "SELECT ?x ?y ?z WHERE { ?x <urn:e> ?y OPTIONAL { ?y <urn:e> ?z . ?z <urn:empty> ?w } }",
        "SELECT ?x ?z ?w WHERE { ?x <urn:e> ?y OPTIONAL { ?y <urn:e> ?z } OPTIONAL { ?z <urn:e> ?w } }",
        "SELECT ?x ?g ?z WHERE { ?x <urn:e> ?y OPTIONAL { GRAPH ?g { ?y <urn:e> ?z } } }",
        "SELECT ?x ?v WHERE { ?x <urn:e> ?y OPTIONAL { ?x <urn:title> ?v } OPTIONAL { ?z <urn:title> ?v } }",
        "SELECT (COUNT(*) AS ?n) WHERE { ?x <urn:e> ?y OPTIONAL { ?y <urn:e> ?z . ?z <urn:e> ?w } }",
        "ASK { ?x <urn:e> ?y OPTIONAL { ?y <urn:empty> ?z } }",
    ] {
        compare_read(&e, text, BIG);
    }
    for text in [
        "SELECT * WHERE { ?x <urn:e> ?y OPTIONAL { ?y <urn:e> ?z FILTER(?z != ?x) } }",
        "SELECT * WHERE { ?x <urn:e> ?y OPTIONAL { ?y <urn:e> ?z OPTIONAL { ?z <urn:e> ?w } } }",
        "SELECT * WHERE { ?x <urn:e> ?y OPTIONAL { ?y <urn:e> ?z } ?z <urn:e> ?w }",
    ] {
        assert!(query(&e, text, Closure).is_err(), "{text}");
    }

    let skew = engine(true);
    let runtime = query(&skew, complete, Closure).unwrap();
    let pool = Governor::new(384);
    let stopped = runtime.execute(&pool, BIG).err().unwrap();
    assert_eq!(stopped.reason, Stop::Bytes);
    assert_eq!((stopped.usage.optional_misses, pool.live_bytes()), (0, 0));
    assert_eq!(compare_read(&skew, complete, BIG).solutions, 2304);
}

#[test]
fn distinct_chooses_bounded_storage() {
    let e = engine(true);
    let ordered = "SELECT (COUNT(DISTINCT ?y) AS ?n) WHERE { ?x <urn:p> ?y }";
    let bitmap = "SELECT (COUNT(DISTINCT ?x) AS ?n) WHERE { ?x <urn:p> ?y }";
    let table = "SELECT DISTINCT ?x ?y WHERE { ?x <urn:p> ?y }";
    let bytes = (e.pack().term_count() as u64 + 1).div_ceil(32) * 4;
    for (text, mode, rows, size) in [
        (ordered, Reduction::Runs, 1, 0),
        (bitmap, Reduction::Bitmap, 48, bytes),
        (table, Reduction::Table, 48, 48 * 16),
    ] {
        let p = query(&e, text, Closure).unwrap();
        let plan = &p.estimate().bind;
        assert_eq!(plan.reduction, mode);
        assert_eq!(plan.estimated_bytes, size);
        let pool = Governor::new(size);
        let limits = Limits { bytes: size, ..BIG };
        let a = p.execute(&pool, limits).unwrap();
        assert_eq!(a.count(), rows);
        assert_eq!(a.usage().distinct_probes, 48);
        assert_eq!(a.usage().peak_bytes, size);
        if text != table {
            assert_eq!(a.rows().count(), 0);
        }
        if text == bitmap {
            let scan = p.estimate().ordered.as_ref().unwrap();
            assert_eq!(scan.reduction, Reduction::Runs);
            assert_eq!(scan.steps[0][0].access, Access::Scan);
            assert_eq!(scan.estimated_bytes, 0);
            assert_eq!(scan.work, e.pack().quad_count() as u64 + 2 * 48);
            assert_eq!(
                p.estimate().choose(Limits {
                    bytes: size - 1,
                    ..BIG
                }),
                Ok(Choice::Ordered)
            );
            let alt = p.execute(&pool, limits).unwrap();
            assert_eq!(alt.choice(), Choice::Ordered);
            assert_eq!(alt.usage().peak_bytes, 0);
            assert_eq!(alt.usage().work, scan.work);
            assert_eq!(answer(&a), answer(&alt));
            assert_eq!(
                p.estimate().choose(Limits {
                    work: scan.work - 1,
                    bytes: 0
                }),
                Err(Stop::AdmissionWork)
            );
        } else if size > 0 {
            assert_eq!(
                p.estimate().choose(Limits {
                    bytes: size - 1,
                    ..BIG
                }),
                Err(Stop::AdmissionBytes)
            );
        }
        drop(a);
        compare_read(&e, text, limits);
    }
    let text = "SELECT DISTINCT ?v WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:absent> ?v } }";
    let u = compare_read(&e, text, BIG);
    assert_eq!((u.solutions, u.optional_misses), (48, 48));
    assert_eq!(
        query(&e, text, Closure)
            .unwrap()
            .execute(&Governor::new(BIG.bytes), BIG)
            .unwrap()
            .count(),
        1
    );
    let count =
        "SELECT (COUNT(DISTINCT ?v) AS ?n) WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:absent> ?v } }";
    let p = query(&e, count, Closure).unwrap();
    let pool = Governor::new(BIG.bytes);
    assert_eq!(p.execute(&pool, BIG).unwrap().count(), 0);
    compare_read(&e, count, BIG);
    for text in [
        "SELECT DISTINCT ?x WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z } }",
        "SELECT DISTINCT ?x ?y WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z } }",
        "SELECT (COUNT(DISTINCT ?z) AS ?n) WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z } }",
        "SELECT DISTINCT ?x ?z WHERE { ?x <urn:e> ?y OPTIONAL { ?y <urn:e> ?z } }",
        "SELECT DISTINCT ?g WHERE { GRAPH ?g { ?x <urn:e> ?y } }",
    ] {
        compare_read(&e, text, BIG);
    }
    // Forty-eight equal mappings must use one OFFSET slot, including table mode.
    for projection in ["?y", "?y ?missing"] {
        let text =
            format!("SELECT DISTINCT {projection} WHERE {{ ?x <urn:p> ?y }} LIMIT 1 OFFSET 1");
        let u = compare_read(&e, &text, BIG);
        assert_eq!(u.solutions, 48);
    }
    let z = "SELECT DISTINCT ?x ?z WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z } } LIMIT 0 OFFSET 12";
    compare_read(&e, z, Limits { work: 0, bytes: 0 });
    let p = query(
        &e,
        "SELECT DISTINCT ?x ?y WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z } }",
        Closure,
    )
    .unwrap();
    let a = p.execute(&pool, BIG).unwrap();
    assert_eq!(a.count(), 48);
    assert!(a.usage().distinct_visits >= 2304 - 48);
    assert_eq!(a.usage().optional_misses, 0);
    let work = a.usage().work;
    drop(a);
    assert_eq!(
        p.execute(
            &pool,
            Limits {
                work: work - 1,
                ..BIG
            }
        )
        .err()
        .unwrap()
        .reason,
        Stop::Work
    );
    assert_eq!(pool.live_bytes(), 0);
    assert_eq!(
        p.execute(&pool, Limits { work, ..BIG }).unwrap().count(),
        48
    );
}
#[test]
fn filter_scope_and_truth() {
    let e = engine(false);
    // An error propagates through NOT. Only true OR error and false AND
    // error suppress it. Missing variables are not absent RDF constants.
    for (expr, n) in [
        ("BOUND(?missing)", 0),
        ("!BOUND(?missing)", 48),
        ("!isIRI(?missing)", 0),
        ("!sameTerm(?missing,?x)", 0),
        ("!sameTerm(?x,<urn:absent>)", 48),
        ("isIRI(?x) && isLiteral(?y)", 0),
        ("isIRI(?missing) || isIRI(?x)", 48),
        ("!(isBlank(?x) && isIRI(?missing))", 48),
        ("sameTerm(?x,?x) && !sameTerm(?x,?y)", 48),
        ("?x=<urn:x3> || ?x=<urn:x5>", 2),
        ("?x!=<urn:x3>", 47),
        ("?x=<urn:x3> && ?x=<urn:x5>", 0),
        ("<urn:x3>=?x && isIRI(?x)", 1),
    ] {
        let text = format!("SELECT ?x WHERE {{ ?x <urn:p> ?y FILTER({expr}) }}");
        let p = query(&e, &text, Closure).unwrap();
        let pool = Governor::new(BIG.bytes);
        assert_eq!(p.execute(&pool, BIG).unwrap().count(), n, "{expr}");
        compare_read(&e, &text, BIG);
    }
    let outer = "SELECT ?x WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z } FILTER(!BOUND(?z)) }";
    let u = compare_read(&e, outer, BIG);
    assert_eq!((u.solutions, u.optional_misses, u.filter_ops), (48, 0, 96));
    let inner = "SELECT ?x WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z FILTER(isLiteral(?z)) } FILTER(!BOUND(?z)) }";
    let u = compare_read(&e, inner, BIG);
    assert_eq!(
        (u.solutions, u.optional_misses, u.filter_ops),
        (48, 48, 144)
    );
    for text in [
        "SELECT ?x ?z WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z FILTER(sameTerm(?z,<urn:z1>)) } }",
        "SELECT ?x ?z WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z } FILTER(sameTerm(?z,<urn:z1>)) }",
        "SELECT ?x ?z WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z FILTER(sameTerm(?z,?x)) } OPTIONAL { ?y <urn:q> ?z FILTER(BOUND(?z)) } }",
        "SELECT DISTINCT ?v WHERE { ?s <urn:title> ?v FILTER(sameTerm(?v,\"alpha\")) }",
        "SELECT ?g WHERE { GRAPH ?g { ?x <urn:e> ?y } FILTER(?g=<urn:g>) }",
        "SELECT (COUNT(DISTINCT ?x) AS ?n) WHERE { ?x <urn:e> ?y FILTER(!sameTerm(?x,?y)) }",
    ] {
        compare_read(&e, text, BIG);
    }
    let pin = "SELECT (COUNT(*) AS ?n) WHERE { ?x <urn:p> ?y FILTER(sameTerm(?x,<urn:x1>) && isIRI(?y)) }";
    let p = query(&e, pin, Closure).unwrap();
    let cost = p.estimate();
    assert_eq!((cost.pinned_variables, cost.filter_nodes), (1, 3));
    assert_eq!(cost.bind.steps[0][0].access, Access::Spo);
    assert_eq!(cost.bind.steps[0][0].physical_width, 1);
    assert_eq!(cost.bind.work, 21);
    let limits = Limits { bytes: 0, work: 21 };
    let u = compare_read(&e, pin, limits);
    assert_eq!((u.work, u.physical_rows, u.filter_ops), (21, 1, 3));
    assert_eq!(
        cost.choose(Limits { work: 20, ..limits }),
        Err(Stop::AdmissionWork)
    );
    for expr in [
        "?x=?y",
        "?y=1",
        "regex(str(?x),'a')",
        "EXISTS { ?x ?p ?y }",
        &format!("{}bound(?x){}", "!(".repeat(65), ")".repeat(65)),
    ] {
        assert!(query(&e, &format!("ASK {{ ?x ?p ?y FILTER({expr}) }}"), Closure).is_err());
    }
}

#[test]
fn skew_sampling() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("skew.ttl");
    let mut data = String::from("@prefix : <urn:> .\n");
    for i in 0..128 {
        data += &format!(
            ":x{i:03} :a :hub ; :c :v{i:03} ; :left :k{i:03} . :hub :b :z{i:03} . :k{i:03} :d :base .\n"
        );
        if i % 4 == 2 {
            data += &format!(":k{i:03} :d :extra .\n");
        }
    }
    data += ":k002 :d :oneMore .\n";
    for i in 0..129 {
        data += &format!(":x{i:03} :wide :k{i:03} .\n");
        if i < 128 {
            data += &format!(":pad{i:03} :one :v . :pad{i:03} :sparse :v .\n");
        }
    }
    data += ":k002 :one :v . :x000 :sparse :v .\n";
    // Only key zero has extra matches. The 32 midpoint probes miss it.
    for i in 0..128 {
        data += &format!(":k{i:03} :rare :base . :k000 :rare :rare{i:03} .\n");
    }
    fs::write(&path, &data).unwrap();
    let e = OntologyEngine::build(
        &[Source {
            path,
            document_id: "skew".into(),
            format: "turtle".into(),
            base_iri: None,
            expected_sha256: format!("{:x}", Sha256::digest(data)),
        }],
        "no-rules-v1",
        &[],
    )
    .unwrap()
    .0;
    // Project a later binding to keep the flat storage boundary observable.
    let read = "PREFIX : <urn:> SELECT ?z WHERE { ?x :a ?y . ?y :b ?z }";
    let p = query(&e, read, Closure).unwrap();
    let plan = &p.estimate().bind;
    let stats = plan.steps[0][1].sample.unwrap();
    assert_eq!(
        (stats.probes, stats.uniform, stats.fanout, stats.max_width),
        (32, 1, 128, 128)
    );
    assert_eq!((plan.estimated_rows, plan.estimated_bytes), (16384, 65536));
    let pool = Governor::new(65536);
    let short = p
        .execute(
            &pool,
            Limits {
                bytes: 65535,
                ..BIG
            },
        )
        .err()
        .unwrap();
    assert_eq!(
        (short.reason, short.usage.work, short.usage.reserved_bytes),
        (Stop::AdmissionBytes, 0, 0)
    );
    let a = p.execute(&pool, BIG).unwrap();
    assert_eq!((a.count(), a.usage().work), (16384, plan.work));
    drop(a);
    let ordered =
        "PREFIX : <urn:> SELECT (COUNT(*) AS ?n) WHERE { ?x :a ?y . ?y :b ?z . ?x :c ?v }";
    let q = query(&e, ordered, Closure).unwrap();
    for plan in [&q.estimate().bind, q.estimate().hash.as_ref().unwrap()] {
        assert_eq!(
            plan.steps[0].iter().map(|s| s.atom).collect::<Vec<_>>(),
            [0, 2, 1]
        );
        assert_eq!(plan.estimated_rows, 16384);
    }
    assert_eq!(compare_read(&e, ordered, BIG).solutions, 16384);
    let program: Vec<Rule> = serde_json::from_value(json!([{"rule_id":"r","body":[["?x","<urn:a>","?y"],["?y","<urn:b>","?z"]],"head":["?x","<urn:reach>","?z"]}])).unwrap();
    let r = rules(&e, Asserted, &program).unwrap();
    assert_eq!(r.estimate().bind.estimated_rows, 16384);
    assert_eq!(
        r.execute(
            &Governor::new(500000),
            Limits {
                bytes: 500000,
                work: 5_000_000
            }
        )
        .unwrap()
        .count(),
        16384
    );
    // No sample sees x000, which is the sole survivor before the hot key.
    // Price a probe for each input but don't multiply the entire first
    // relation by 128 again. Actual execution remains guarded independently.
    let sparse = "PREFIX : <urn:> SELECT ?z WHERE { ?x :a ?y . ?y :b ?z . ?x :sparse ?v }";
    let p = query(&e, sparse, Closure).unwrap();
    let plan = &p.estimate().bind;
    let probe = plan.steps[0][1];
    assert_eq!(
        (
            probe.atom,
            probe.sample.unwrap().total_width,
            probe.predicted_matches
        ),
        (2, 0, 1)
    );
    assert_eq!((plan.estimated_rows, plan.estimated_bytes), (128, 512));
    let u = compare_read(
        &e,
        sparse,
        Limits {
            bytes: 512,
            work: plan.work,
        },
    );
    assert_eq!((u.solutions, u.peak_bytes, u.work), (128, 512, plan.work));
    let thin = "PREFIX : <urn:> SELECT ?x WHERE { ?x :wide ?y . ?y :one ?z }";
    let p = query(&e, thin, Closure).unwrap();
    let probe = p.estimate().bind.steps[0][1];
    assert_eq!(
        (
            probe.incoming,
            probe.sample.unwrap().total_width,
            probe.predicted_matches
        ),
        (129, 1, 5)
    );
    assert_eq!(compare_read(&e, thin, BIG).solutions, 1);
    let varied = "PREFIX : <urn:> SELECT ?x WHERE { ?x :left ?y . ?y :d ?z }";
    let p = query(&e, varied, Closure).unwrap();
    let s = p.estimate().bind.steps[0][1].sample.unwrap();
    assert_eq!((s.probes, s.total_width, s.fanout), (32, 65, 3));
    assert_eq!(compare_read(&e, varied, BIG).solutions, 161);
    let missed = "PREFIX : <urn:> SELECT ?x WHERE { ?x :left ?y . ?y :rare ?z }";
    let p = query(&e, missed, Closure).unwrap();
    let estimate = &p.estimate().bind;
    assert_eq!(estimate.steps[0][1].sample.unwrap().max_width, 1);
    assert_eq!(estimate.estimated_rows, 128);
    let stopped = p
        .execute(&pool, Limits { bytes: 512, ..BIG })
        .err()
        .unwrap();
    assert_eq!(stopped.reason, Stop::Bytes);
    assert_eq!((stopped.usage.peak_bytes, pool.live_bytes()), (512, 0));
    assert_eq!(compare_read(&e, missed, BIG).solutions, 256);
    let mut rows = e.pack().matching(None, None, None, None, Inferred);
    assert!(rows.physical_at(0).is_none() && rows.physical_at(usize::MAX).is_none());
    assert!(rows.next().is_none());
    let mut rows = e.pack().matching(None, None, None, None, Closure);
    assert_eq!(rows.physical_at(0), rows.next());
    assert_eq!(rows.physical_at(0), rows.next());
}

#[test]
fn partial_hash_tables() {
    let e = engine(false);
    let text = "SELECT (COUNT(*) AS ?n) WHERE { ?x <urn:p> ?y . ?y <urn:q> ?z . ?x <urn:p> ?w }";
    let request = query(&e, text, Closure).unwrap();
    let f = request.estimate();
    let table = 24 * 48;
    let hash = f.hash.as_ref().unwrap();
    assert_eq!((hash.scratch_bytes, hash.work), (2 * table, 1008));
    assert_eq!(f.bind.work, 1744);
    assert_eq!(f.hybrid.len(), 1);
    let mix = &f.hybrid[0];
    assert_eq!(
        (mix.work, mix.scratch_bytes, mix.estimated_bytes),
        (1376, table, table)
    );
    let limit = Limits {
        work: 1743,
        bytes: table,
    };
    let scarce = Limits {
        bytes: table - 1,
        ..limit
    };
    let tight = Limits {
        work: mix.work,
        ..limit
    };
    assert_eq!(f.choose(tight), Ok(Choice::Hybrid(0)));
    assert_eq!(
        f.choose(Limits {
            work: mix.work - 1,
            ..tight
        }),
        Err(Stop::AdmissionWork)
    );
    assert_eq!(f.choose(scarce), Err(Stop::AdmissionWork));
    assert_eq!(
        f.choose(Limits {
            bytes: 2 * table - 1,
            ..limit
        }),
        Ok(Choice::Hybrid(0))
    );
    assert_eq!(
        f.choose(Limits {
            bytes: 2 * table,
            ..limit
        }),
        Ok(Choice::Hash)
    );
    assert_eq!(f.choose(Limits { bytes: 0, ..BIG }), Ok(Choice::Bind));
    let pool = Governor::new(3 * table);
    let first = request.execute(&pool, BIG).unwrap();
    let second = request.execute(&pool, BIG).unwrap();
    assert_eq!(
        (first.choice(), second.choice()),
        (Choice::Hash, Choice::Hybrid(0))
    );
    assert_eq!(
        (first.count(), second.count(), pool.live_bytes()),
        (48, 48, 3 * table)
    );
    let busy = request.execute(&pool, limit).err().unwrap();
    assert_eq!((busy.reason, busy.usage.work), (Stop::Busy, 0));
    let third = request.execute(&pool, BIG).unwrap();
    assert_eq!((third.choice(), third.count()), (Choice::Bind, 48));
    drop((first, second, third));
    assert_eq!(pool.live_bytes(), 0);
    let a = request.execute(&pool, limit).unwrap();
    let u = a.usage();
    assert_eq!(u.reserved_bytes, table);
    assert_eq!(u.physical_rows, 3 * 48);
    assert!(u.work <= request.envelope(limit).unwrap().work_upper.unwrap());
    assert_eq!(
        answer(&a),
        serde_json::from_slice::<Value>(&e.query(text, Closure).unwrap()).unwrap()
    );
    drop(a);
    let err = request
        .execute(
            &pool,
            Limits {
                work: u.work - 1,
                ..limit
            },
        )
        .err()
        .unwrap();
    assert!(matches!(err.reason, Stop::AdmissionWork | Stop::Work));
    assert!(err.usage.work < u.work);
    assert_eq!(pool.live_bytes(), 0);

    let projection = text.replace("(COUNT(*) AS ?n)", "?x ?z");
    let u = compare_read(
        &e,
        &projection,
        Limits {
            bytes: table + 48 * 8,
            ..BIG
        },
    );
    assert_eq!(u.peak_bytes, table + 48 * 8);
    // Rule frontier storage must survive table compaction. The two
    // remaining atoms introduce independent variables on the same key.
    let r: Vec<Rule> = serde_json::from_value(json!([{"rule_id":"r",
        "head":["?x","<urn:seen>","?z"],"body":[["?x","<urn:p>","?y"],
        ["?y","<urn:q>","?z"],["?x","<urn:p>","?w"]]}]))
    .unwrap();
    let task = rules(&e, Asserted, &r).unwrap();
    let limits = Limits {
        bytes: table + 48 * 24,
        ..BIG
    };
    let mixed = task.execute(&pool, limits).unwrap();
    assert_eq!(mixed.choice(), Choice::Hybrid(0));
    assert_eq!(
        (mixed.count(), mixed.usage().peak_bytes),
        (48, limits.bytes)
    );
    let got: std::collections::BTreeSet<_> = mixed.facts().collect();
    drop(mixed);
    let reference = task
        .execute(
            &pool,
            Limits {
                bytes: 48 * 24,
                ..BIG
            },
        )
        .unwrap();
    assert_eq!(reference.choice(), Choice::Bind);
    assert_eq!(got, reference.facts().collect());
}

#[test]
fn multiple_hybrid_offsets_and_optional() {
    let e = engine(false);
    // The first build no longer fits. Compact a later, smaller build
    // immediately after DISTINCT heads without corrupting output links.
    let text = "SELECT DISTINCT ?x ?t WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z } OPTIONAL { ?x <urn:e> ?t } }";
    let p = query(&e, text, Closure).unwrap();
    let f = p.estimate();
    let thin = &f.hybrid[0];
    assert_eq!(thin.reduction, Reduction::Table);
    assert!(thin.steps[0][1].hash_slot.is_none() && thin.steps[0][2].hash_slot.is_some());
    // Five default and two named edges occupy physical slots before union deduplication.
    assert_eq!(thin.scratch_bytes, 48 * 4 + 7 * 24);
    let limit = Limits {
        bytes: thin.estimated_bytes,
        ..BIG
    };
    assert_eq!(f.choose(limit), Ok(Choice::Hybrid(0)));
    let u = compare_read(&e, text, limit);
    assert_eq!((u.optional_misses, u.peak_bytes), (48, limit.bytes));
    for levels in [3, 4, 5, 15] {
        let mut text = String::from("SELECT (COUNT(*) AS ?n) WHERE { ?x <urn:p> ?y ");
        for i in 0..levels {
            text.push_str(&format!(
                "OPTIONAL {{ ?y <urn:q> ?v{i} FILTER(isIRI(?v{i})) }} "
            ));
        }
        text.push('}');
        let p = query(&e, &text, Closure).unwrap();
        let f = p.estimate();
        assert_eq!(f.hybrid.len(), levels - 1);
        for k in 1..levels {
            let bytes = (k * 48 * 24) as u64;
            let bound = Limits { bytes, ..BIG };
            let pool = Governor::new(bytes);
            let a = p.execute(&pool, bound).unwrap();
            assert_eq!(a.choice(), Choice::Hybrid((k - 1) as u8));
            assert_eq!(a.count(), 48);
            assert_eq!(
                (a.usage().peak_bytes, a.usage().reserved_bytes),
                (bytes, bytes)
            );
            assert_eq!(a.usage().filter_ops, (levels * 48) as u64);
            assert_eq!(a.usage().optional_misses, 0);
            drop(a);
            assert_eq!(pool.live_bytes(), 0);
        }
    }
}

#[test]
fn projection_blocks() {
    let tmp = tempfile::tempdir().unwrap();
    let path = tmp.path().join("blocks.trig");
    let mut data = String::from("@prefix : <urn:> .\n");
    for i in 0..128 {
        data += &format!(":x{i:03} :root :key . :key :next :z{i:03} .\n");
    }
    data += ":other { :x001 :root :key . } :key :next :extra .";
    fs::write(&path, &data).unwrap();
    let e = OntologyEngine::build(
        &[Source {
            path,
            document_id: "blocks".into(),
            format: "trig".into(),
            base_iri: None,
            expected_sha256: format!("{:x}", Sha256::digest(data)),
        }],
        "no-rules-v1",
        &[],
    )
    .unwrap()
    .0;
    let text = "PREFIX : <urn:> SELECT ?x WHERE { ?x :root ?y . ?y :next ?z }";
    let p = query(&e, text, Closure).unwrap();
    let f = p.estimate();
    let cap = 129 * 12;
    assert!(f.bind.grouped);
    assert_eq!(
        (f.bind.estimated_rows, f.bind.estimated_bytes),
        (129 * 129, cap)
    );
    let limits = Limits { bytes: cap, ..BIG };
    assert_eq!(p.envelope(limits).unwrap().reservation, cap);
    let pool = Governor::new(BIG.bytes);
    let denied = p
        .execute(
            &pool,
            Limits {
                bytes: cap - 1,
                ..BIG
            },
        )
        .err()
        .unwrap();
    assert_eq!(
        (denied.reason, denied.usage.work, pool.live_bytes()),
        (Stop::AdmissionBytes, 0, 0)
    );
    let a = p.execute(&pool, limits).unwrap();
    assert_eq!(a.choice(), Choice::Bind);
    // Physical input includes x001 twice. Default graph union emits it once.
    assert_eq!(a.count(), 128 * 129);
    assert_eq!(a.usage().peak_bytes, 128 * 12);
    let expected = (0..128).flat_map(|i| std::iter::repeat_n(format!("<urn:x{i:03}>"), 129));
    assert!(a.rows().map(|row| p.term(row[0]).unwrap()).eq(expected));
    assert!(
        a.grouped_rows()
            .unwrap()
            .flat_map(|(row, count)| (0..count).map(move |_| row))
            .eq(a.rows())
    );
    let h = p.execute(&pool, BIG).unwrap();
    assert_eq!(h.choice(), Choice::Hash);
    assert!(f.hash.as_ref().unwrap().grouped);
    assert_eq!(h.usage().reserved_bytes, 129 * 24 + cap);
    assert!(h.rows().eq(a.rows()));
    let exact = Limits {
        work: a.usage().work,
        ..limits
    };
    assert!(exact.work < f.bind.work);
    drop((a, h));
    assert_eq!(pool.live_bytes(), 0);

    let envelope = p.envelope(exact).unwrap();
    assert_eq!((envelope.choice, envelope.reservation), (Choice::Bind, cap));
    let small_pool = Governor::new(cap - 1);
    let busy = p.execute(&small_pool, exact).err().unwrap();
    assert_eq!(
        (busy.reason, busy.usage.work, small_pool.live_bytes()),
        (Stop::Busy, 0, 0)
    );
    let zero = p.execute(&pool, Limits { work: 0, ..exact }).err().unwrap();
    assert_eq!(
        (zero.reason, zero.usage.work, pool.live_bytes()),
        (Stop::AdmissionWork, 0, 0)
    );
    let p_tight = p.execute(&pool, exact).unwrap();
    assert_eq!(p_tight.choice(), Choice::Bind);
    assert_eq!(p_tight.retried_from(), None);
    assert_eq!(p_tight.usage().work, exact.work);
    assert_eq!(p_tight.usage().reserved_bytes, cap);
    assert_eq!(p_tight.usage().peak_bytes, 128 * 12);
    let expected = (0..128).flat_map(|i| std::iter::repeat_n(format!("<urn:x{i:03}>"), 129));
    assert!(
        p_tight
            .rows()
            .map(|row| p.term(row[0]).unwrap())
            .eq(expected)
    );
    drop(p_tight);
    let denied = p
        .execute(
            &pool,
            Limits {
                work: exact.work - 1,
                ..exact
            },
        )
        .err()
        .unwrap();
    assert_eq!(
        (denied.reason, denied.usage.work, pool.live_bytes()),
        (Stop::Work, exact.work - 1, 0)
    );

    // Projected IDs must stay fixed for the entire subtree. DISTINCT has
    // its own key storage, and an OPTIONAL-only slot can vary or be absent.
    for other in [
        text.replace("SELECT ?x", "SELECT ?x ?z"),
        text.replace("SELECT ?x", "SELECT DISTINCT ?x"),
        "PREFIX : <urn:> SELECT ?x ?z WHERE { ?x :root ?y OPTIONAL { ?y :next ?z } }".into(),
    ] {
        let task = query(&e, &other, Closure).unwrap();
        assert!(!task.estimate().bind.grouped);
        assert!(
            task.estimate()
                .hash
                .as_ref()
                .is_none_or(|plan| !plan.grouped)
        );
    }
    // Filter removes a whole root. A skipped prefix and an early LIMIT
    // cut different blocks. The absent variable stays unbound.
    let sliced = "PREFIX : <urn:> SELECT ?x ?y ?missing WHERE { ?x :root ?y OPTIONAL { ?y :next ?z } FILTER(?x != :x001) } OFFSET 127 LIMIT 513";
    let task = query(&e, sliced, Closure).unwrap();
    assert!(task.estimate().bind.grouped);
    let a = task
        .execute(
            &pool,
            Limits {
                bytes: 129 * 20,
                ..BIG
            },
        )
        .unwrap();
    assert_eq!(a.count(), 513);
    assert_eq!(a.usage().peak_bytes, 5 * 20);
    let mut expected = (0..128)
        .filter(|i| *i != 1)
        .flat_map(|i| std::iter::repeat_n(format!("<urn:x{i:03}>"), 129))
        .skip(127)
        .take(513);
    for row in a.rows() {
        assert_eq!(task.term(row[0]), expected.next().as_deref());
        assert_eq!(task.term(row[1]), Some("<urn:key>"));
        assert_eq!(row[2], u32::MAX);
    }
    assert!(expected.next().is_none());
    let expected: Vec<_> = a
        .rows()
        .map(|row| {
            json!({
                "x":{"type":"uri","value":task.term(row[0]).unwrap().trim_matches(['<','>'])},
                "y":{"type":"uri","value":"urn:key"}
            })
        })
        .collect();
    assert_eq!(answer(&a)["results"]["bindings"], json!(expected));
}

#[test]
fn rule_dependencies_keep_variable_head_and_body_candidates() {
    let engine = engine(false);
    let rule = |name: &str, head: [&str; 4], body: [&str; 4]| Rule {
        rule_id: name.into(),
        head: head.map(str::to_owned).into(),
        body: vec![body.map(str::to_owned).into()],
        filters: vec![],
    };
    let program = [
        rule(
            "variable-body",
            ["DEFAULT", "?s", "<urn:finished>", "<urn:checkpoint>"],
            ["DEFAULT", "?s", "?predicate", "<urn:checkpoint>"],
        ),
        rule(
            "fixed-body",
            ["DEFAULT", "?s", "<urn:fixed>", "<urn:checkpoint>"],
            ["DEFAULT", "?s", "<urn:same>", "<urn:from-variable>"],
        ),
        rule(
            "variable-head",
            ["DEFAULT", "?s", "?predicate", "<urn:from-variable>"],
            ["DEFAULT", "?s", "?predicate", "<urn:a>"],
        ),
    ];
    let task = rules(&engine, Closure, &program).unwrap();
    let pool = Governor::new(BIG.bytes);
    let derived = task.execute(&pool, BIG).unwrap();
    let facts: Vec<_> = derived
        .rows()
        .map(|row| {
            (
                task.term(row[1]).unwrap(),
                task.term(row[2]).unwrap(),
                task.term(row[3]).unwrap(),
            )
        })
        .collect();
    assert!(facts.contains(&("<urn:a>", "<urn:same>", "<urn:from-variable>")));
    assert!(facts.contains(&("<urn:a>", "<urn:fixed>", "<urn:checkpoint>")));
    assert!(facts.contains(&("<urn:a>", "<urn:finished>", "<urn:checkpoint>")));
}
