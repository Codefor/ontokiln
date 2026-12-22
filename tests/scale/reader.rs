//! One process per workload so the other scale tests and earlier runs cannot
//! affect allocator or RSS measurements. Only the parent runs external tools.
#[path = "../../examples/support/allocations.rs"]
mod allocations;
#[path = "../../examples/v4_reader_fixture.rs"]
#[allow(dead_code)]
mod fixture;

use allocations::{LARGEST, LIVE, PEAK};
use ontokiln::engine::{
    OntologyEngine,
    controlled::{Options, Status, query},
};
use ontokiln_pack::v4::View;
use serde_json::Value;
use std::{
    env,
    io::{self, BufRead, BufReader, Write},
    path::Path,
    process::{Command, Stdio},
    sync::atomic::Ordering::Relaxed,
};
use tempfile::tempdir;

const LARGE: &str = "SELECT ?s ?x WHERE {
    { SELECT ?s ?p ?o WHERE { ?s ?p ?o } LIMIT 179999 }
    { SELECT ?x ?y ?z WHERE { ?x ?y ?z } LIMIT 179999 }
} LIMIT 1";
// Same scan counts. Discard the prefix rather than keeping it in the build side.
const SMALL: &str = "SELECT ?s ?x WHERE {
    { SELECT ?s ?p ?o WHERE { ?s ?p ?o } LIMIT 2 }
    { SELECT ?x ?y ?z WHERE { ?x ?y ?z } OFFSET 179997 LIMIT 2 }
} LIMIT 1";
const ASK: &str = "ASK { ?s <urn:example:hasEvidence> ?o }";
const COUNT: &str = "SELECT (COUNT(*) AS ?n) WHERE { ?s ?p ?o . ?x ?y ?z }";
const SORT: &str = "SELECT ?s ?o WHERE { ?s <urn:example:hasEvidence> ?o } ORDER BY ?s";

// Name, query, scan budget, peak live rows, expected status.
const CASES: &[(&str, &str, u64, u64, Status)] = &[
    ("ask", ASK, 1, 0, Status::Complete),
    ("large", LARGE, 180000, 179999, Status::Complete),
    (
        "large-stop",
        LARGE,
        179999,
        179999,
        Status::ScanBudgetExceeded,
    ),
    ("small", SMALL, 180000, 2, Status::Complete),
    ("small-stop", SMALL, 179999, 2, Status::ScanBudgetExceeded),
    (
        "count-stop",
        COUNT,
        180000,
        180001,
        Status::ScanBudgetExceeded,
    ),
    (
        "sort-stop",
        SORT,
        180000,
        180000,
        Status::ScanBudgetExceeded,
    ),
];

fn sample(pack: &Path, case: usize) {
    let (name, text, scans, rows, status) = CASES[case];
    let reader = OntologyEngine::load_pack(pack).unwrap();
    let input = io::stdin(); // Allocate the sample handshake buffer before round 11.
    for round in 1..=50 {
        let start = LIVE.load(Relaxed);
        PEAK.store(start, Relaxed);
        LARGEST.store(0, Relaxed);
        let reply = query(
            &reader,
            text,
            View::Asserted,
            &Options {
                max_scan_rows: Some(scans),
                ..Options::default()
            },
        );
        let largest = LARGEST.load(Relaxed);
        let peak = PEAK.load(Relaxed).saturating_sub(start);
        // Gate individual allocator requests, not OS-dependent resident memory.
        assert!(largest <= 64 * 1024, "{name}: requested {largest} bytes");
        assert_eq!(reply.report.status, status, "{name}");
        assert_eq!(reply.report.scan_rows, scans, "{name}");
        assert_eq!(reply.report.peak_buffered_rows, rows, "{name}");
        if status == Status::Complete {
            let answer: Value = serde_json::from_slice(reply.answer.as_ref().unwrap()).unwrap();
            if text == ASK {
                assert_eq!(answer["boolean"], true);
            } else {
                assert_eq!(answer["results"]["bindings"].as_array().unwrap().len(), 1);
            }
        } else {
            assert!(reply.answer.is_none());
        }
        drop(reply);
        if round == 11 || round == 50 {
            let live = LIVE.load(Relaxed);
            println!(
                "\nreader-sample {name} round={round} scans={scans} rows={rows} live={live} peak={peak} largest={largest}"
            );
            io::stdout().flush().unwrap();
            assert_ne!(input.read_line(&mut String::new()).unwrap(), 0);
        }
        let check = query(&reader, ASK, View::Asserted, &Options::default());
        assert_eq!(check.report.status, Status::Complete);
        let answer: Value = serde_json::from_slice(check.answer.as_ref().unwrap()).unwrap();
        assert_eq!(answer["boolean"], true);
    }
}

fn observe(pid: u32, line: &str) {
    let pid = pid.to_string();
    let rss = Command::new("ps")
        .args(["-o", "rss=", "-p", &pid])
        .output()
        .ok()
        .filter(|out| out.status.success())
        .and_then(|out| {
            String::from_utf8(out.stdout)
                .ok()?
                .trim()
                .parse::<u64>()
                .ok()
        });
    eprintln!("{line} rss_kib={rss:?}");
    #[cfg(target_os = "macos")]
    match Command::new("/usr/bin/vmmap")
        .args(["-summary", "-pages", &pid])
        .output()
    {
        Ok(out) if out.status.success() => {
            for row in String::from_utf8_lossy(&out.stdout)
                .lines()
                .filter(|s| s.trim_start().starts_with("MALLOC_LARGE") || s.contains("RESIDENT"))
            {
                eprintln!("{row}");
            }
        }
        _ => eprintln!("vmmap unavailable"),
    }
}

#[test]
#[ignore = "same-reader release-scale allocation and recovery regression"]
fn repeated_buffers() {
    if let Some(path) = env::var_os("ONTOKILN_SAMPLE_PACK") {
        sample(
            Path::new(&path),
            env::var("ONTOKILN_SAMPLE_INDEX").unwrap().parse().unwrap(),
        );
        return;
    }
    let dir = tempdir().unwrap();
    let pack = dir.path().join("reader.pack");
    fixture::write_fixture(&pack, 12_460_000, 19_830).unwrap();
    for (index, (name, ..)) in CASES.iter().enumerate() {
        let mut child = Command::new(env::current_exe().unwrap())
            .args([
                "--ignored",
                "--exact",
                "reader::repeated_buffers",
                "--nocapture",
            ])
            .env("ONTOKILN_SAMPLE_PACK", &pack)
            .env("ONTOKILN_SAMPLE_INDEX", index.to_string())
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .spawn()
            .unwrap();
        let mut samples = 0;
        for line in BufReader::new(child.stdout.take().unwrap()).lines() {
            let line = line.unwrap();
            if line.starts_with("reader-sample ") {
                observe(child.id(), &line);
                writeln!(child.stdin.as_mut().unwrap()).unwrap();
                samples += 1;
            }
        }
        assert!(child.wait().unwrap().success(), "{name}");
        assert_eq!(samples, 2, "{name}");
    }
}
