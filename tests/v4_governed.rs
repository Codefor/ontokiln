//! Independent resource boundaries and semantic checks for the compiled entry.
use View::{Asserted, Closure, Inferred};
use ontokiln::engine::{OntologyEngine, governed::*};
use ontokiln_compiler::{v4::Source, v4_materialize::Rule};
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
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
    assert_eq!(
        rules(&full, Closure, &p)
            .unwrap()
            .execute(&pool, BIG)
            .unwrap()
            .count(),
        0
    );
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
        "SELECT DISTINCT ?x WHERE { ?x ?p ?o }",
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
    let data = r#"@prefix : <urn:> . :a :p <<( :s :r :o )>>, :i, "label"@en ."#;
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
}
