//! Compare the execution ledger to independent System allocator requests.
//! Single-threaded binary. Parsing, the shared Pack and serialization are outside
//! the measured interval, just as they are outside the workspace contract.
#[path = "../examples/support/allocations.rs"]
mod allocations;
use allocations::{LARGEST, LIVE, PEAK};
use ontokiln::engine::{OntologyEngine, governed::*};
use ontokiln_pack::v4::View::Closure;
use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement};

use std::sync::atomic::Ordering::Relaxed;

fn measure(
    task: &Prepared<'_>,
    bytes: u64,
    work: u64,
    expected: Result<(Choice, u64), Stop>,
    slab: u64,
) {
    let pool = Governor::new(bytes);
    let before = LIVE.load(Relaxed);
    PEAK.store(before, Relaxed);
    LARGEST.store(0, Relaxed);
    let result = task.execute(&pool, Limits { bytes, work });
    let peak = PEAK.load(Relaxed) - before;
    let largest = LARGEST.load(Relaxed);
    let live = LIVE.load(Relaxed) - before;
    let held = pool.live_bytes();
    let (actual, usage) = match result {
        Ok(a) => (Ok((a.choice(), a.count())), a.usage()),
        Err(e) => (Err(e.reason), e.usage),
    };
    assert_eq!(LIVE.load(Relaxed), before);
    assert_eq!(pool.live_bytes(), 0);
    assert_eq!(actual, expected);
    assert_eq!(usage.reserved_bytes, slab);
    assert!(usage.peak_bytes <= slab && slab <= bytes && usage.work <= work);
    assert_eq!(peak as u64, slab);
    assert_eq!(largest as u64, slab);
    assert_eq!(live as u64, held);
    assert_eq!(held, if expected.is_ok() { slab } else { 0 });
}

fn main() {
    // All 32 left rows share a join key with all 32 right rows.
    let mut terms = vec![
        "<urn:mid>".to_owned(),
        "<urn:p>".to_owned(),
        "<urn:q>".to_owned(),
    ];
    terms.extend((0..32).map(|i| format!("<urn:x{i:02}>")));
    terms.extend((0..32).map(|i| format!("<urn:z{i:02}>")));
    let rows = (0..32)
        .flat_map(|i| [[DEFAULT_GRAPH, 3 + i, 1, 0], [DEFAULT_GRAPH, 0, 2, 35 + i]])
        .map(|quad| Statement {
            quad,
            asserted: true,
            sources: vec![],
        })
        .collect();
    let pack = PackV4::from_statements(terms, rows, Metadata::new("no-rules-v1", true)).unwrap();
    let e = OntologyEngine::from_pack(pack).unwrap();
    let count = query(
        &e,
        "SELECT (COUNT(*) AS ?n) WHERE { ?x <urn:p> ?y . ?y <urn:q> ?z }",
        Closure,
    )
    .unwrap();
    let rows = query(
        &e,
        "SELECT ?x WHERE { ?x <urn:p> ?y . ?y <urn:q> ?z }",
        Closure,
    )
    .unwrap();
    let program = serde_json::from_str::<Vec<_>>(
        r#"[{"rule_id":"step","body":[["?x","<urn:p>","?y"]],"head":["?x","<urn:edge>","?y"]}]"#,
    )
    .unwrap();
    let rule = rules(&e, Closure, &program).unwrap();
    let unique = query(
        &e,
        "SELECT (COUNT(DISTINCT ?x) AS ?n) WHERE { ?x <urn:p> ?y }",
        Closure,
    )
    .unwrap();
    let right = query(
        &e,
        "SELECT (COUNT(DISTINCT ?z) AS ?n) WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z } }",
        Closure,
    )
    .unwrap();
    let pairs = query(
        &e,
        "SELECT DISTINCT ?x ?y WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z } }",
        Closure,
    )
    .unwrap();
    let filtered = query(
        &e, "SELECT (COUNT(*) AS ?n) WHERE { ?x <urn:p> ?y OPTIONAL { ?y <urn:q> ?z FILTER(isLiteral(?z)) } FILTER(!BOUND(?z)) }",Closure
    ).unwrap();
    let mixed = query(
        &e,
        "SELECT (COUNT(*) AS ?n) WHERE { ?x <urn:p> ?y . ?y <urn:q> ?z . ?x <urn:p> ?w }",
        Closure,
    )
    .unwrap();
    let blocks = query(
        &e,
        "SELECT ?x WHERE { ?x <urn:p> ?y . ?a <urn:q> ?z }",
        Closure,
    )
    .unwrap();
    let work = 100_000;
    for _ in 0..16 {
        measure(&blocks, 384, work, Ok((Choice::Bind, 1024)), 384);
        measure(&blocks, 383, work, Err(Stop::AdmissionBytes), 0);
        measure(&mixed, 768, work, Ok((Choice::Hybrid(0), 1024)), 768);
        measure(&mixed, 768, 1200, Err(Stop::Work), 768);
        measure(&count, 0, work, Ok((Choice::Bind, 1024)), 0);
        measure(&count, 768, work, Ok((Choice::Hash, 1024)), 768);
        measure(&rows, 127, work, Err(Stop::AdmissionBytes), 0);
        measure(&rows, 128, work, Err(Stop::Bytes), 128);
        measure(&rows, 4100, work, Ok((Choice::Bind, 1024)), 4100);
        measure(&rows, 4095, work, Err(Stop::Bytes), 4092);
        measure(&rows, 4864, 500, Err(Stop::Work), 4864);
        measure(&rows, 4864, work, Ok((Choice::Hash, 1024)), 4864);
        measure(&rule, 768, work, Ok((Choice::Bind, 32)), 768);
        measure(&filtered, 0, work, Ok((Choice::Bind, 32)), 0);
        measure(&filtered, 768, work, Ok((Choice::Hash, 32)), 768);
        measure(&filtered, 768, 800, Err(Stop::Work), 768);
        measure(&unique, 12, work, Ok((Choice::Bind, 32)), 12);
        measure(&unique, 11, work, Ok((Choice::Ordered, 32)), 0);
        measure(&unique, 0, 127, Err(Stop::AdmissionWork), 0);
        measure(&right, 780, work, Ok((Choice::Hash, 32)), 780);
        measure(&pairs, 1280, work, Ok((Choice::Hash, 32)), 1280);
    }
    println!("Verified 336 allocator peaks, live balances and full releases");
}
