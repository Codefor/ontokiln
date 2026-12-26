//! Frozen multi-bucket rule closures with an independent diamond-ladder oracle.
use anyhow::{Context, Result, ensure};
use clap::Parser;
use ontokiln::engine::{
    OntologyEngine,
    governed::{self, Answer, Choice, Governor, Limits, Stop},
};
use ontokiln_compiler::{v4::Source, v4_materialize::Rule};
use ontokiln_pack::v4::{DEFAULT_GRAPH, View::Closure};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::{collections::BTreeMap, fmt::Write as _, fs, time::Instant};

const BASE: &str = "urn:multibucket:";
const DEPTH: usize = 2048;

#[derive(Parser)]
struct Args {
    #[arg(long, default_value_t = 32, value_parser = clap::value_parser!(u16).range(2..=512))]
    buckets: u16,
    #[arg(long, default_value_t = 0, value_parser = clap::value_parser!(u32).range(..=65536))]
    extra_ids: u32,
    #[arg(long, default_value_t = DEPTH as u16, value_parser = clap::value_parser!(u16).range(2..=DEPTH as i64))]
    depth: u16,
    /// Place each candidate object in one hash bucket when using 32 buckets.
    #[arg(long)]
    collide: bool,
    /// Compare first-pass admission, reference cost and whole-run bounds.
    #[arg(long)]
    sweep: bool,
}

fn main() -> Result<()> {
    let args = Args::parse();
    let buckets = usize::from(args.buckets);
    let depth = usize::from(args.depth);
    ensure!(!args.collide || (buckets == 32 && args.extra_ids == 0));
    let mut source = format!("@prefix : <{BASE}> .\n:root :seed :c00000 .\n");
    let mut expected = vec!["c00000".to_string()];
    let spare_prefix = if args.collide { "cZ-spare" } else { "z-spare" };
    for i in 1..buckets {
        let seed = format!("{spare_prefix}{i:05}");
        writeln!(source, ":root :seed :{seed} .")?;
        expected.push(seed);
    }
    for i in 0..depth {
        let left = format!("a{i:05}");
        let right = format!("b{:05}", depth - i);
        let next = format!("c{:05}", i + 1);
        writeln!(source, ":c{i:05} :edge :{left}, :{right} .")?;
        writeln!(source, ":{left} :edge :{next} .\n:{right} :edge :{next} .")?;
        expected.extend([left, right, next]);
    }
    for i in 0..args.extra_ids {
        writeln!(source, ":unrelated :extra :b-pad{i:05} .")?;
    }
    if args.collide {
        // Insert 31 dictionary terms after every candidate. The term IDs
        // form a stride of 32, independent of the initial dictionary ID.
        for object in &expected {
            for i in 0..(buckets - 1) {
                writeln!(source, ":unrelated :extra :{object}pad{i:02} .")?;
            }
        }
    }
    let digest = format!("{:x}", Sha256::digest(source.as_bytes()));
    let dir = tempfile::tempdir()?;
    let path = dir.path().join("diamond.ttl");
    fs::write(&path, source)?;
    let (engine, stats) = OntologyEngine::build(
        &[Source {
            path,
            expected_sha256: digest.clone(),
            document_id: "multibucket-v1".into(),
            format: "turtle".into(),
            base_iri: None,
        }],
        "no-rules-v1",
        &[],
    )?;

    let iri = |local: &str| format!("<{BASE}{local}>");
    let mut bucket_residues = BTreeMap::new();
    if args.sweep || args.collide {
        for object in &expected {
            let id = engine
                .pack()
                .term_id(&iri(object))
                .context("fixture object")?;
            *bucket_residues.entry(id as usize % buckets).or_insert(0) += 1;
        }
    }
    if args.collide {
        ensure!(bucket_residues.len() == 1, "fixture objects must collide");
    }
    let root = iri("root");
    let reach = iri("reach");
    let rules: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"seed","head":[root,reach,"?v"],"body":[[root,iri("seed"),"?v"]]},
        {"rule_id":"walk","head":[root,reach,"?v"],"body":[[root,reach,"?u"],["?u",iri("edge"),"?v"]]}
    ]))?;
    let begin = Instant::now();
    let task = governed::rules(&engine, Closure, &rules)?;
    let prepare_ns = begin.elapsed().as_nanos();
    let scratch = 4 * buckets as u64;
    let bytes = scratch + 20 * expected.len() as u64;
    ensure!(task.estimate().bind.scratch_bytes == scratch);
    let pool = Governor::new(bytes);
    let wide = Limits {
        bytes,
        work: u64::MAX,
    };
    let begin = Instant::now();
    let envelope = task
        .envelope(wide)
        .map_err(|stop| anyhow::anyhow!("diamond envelope: {stop:?}"))?;
    let envelope_ns = begin.elapsed().as_nanos();
    let begin = Instant::now();
    let result = task.execute(&pool, wide)?;
    let execution_ns = begin.elapsed().as_nanos();
    let check = |answer: &Answer<'_, '_>| -> Result<()> {
        ensure!(answer.count() == expected.len() as u64);
        let mut rows = answer.facts();
        for object in &expected {
            let [g, s, p, o] = rows.next().context("missing inferred fact")?;
            let term = |id| answer.prepared().term(id);
            ensure!(
                g == DEFAULT_GRAPH
                    && term(s) == Some(&root)
                    && term(p) == Some(&reach)
                    && term(o) == Some(iri(object).as_str())
            );
        }
        ensure!(rows.next().is_none());
        Ok(())
    };
    check(&result)?;
    let usage = result.usage();
    ensure!(usage.peak_bytes == bytes && usage.rounds == 2 * depth as u64 + 2);
    ensure!(envelope.work_upper.is_some_and(|upper| usage.work <= upper));
    ensure!(usage.hash_visits == 0 && result.choice() == Choice::Bind);
    let attempts = (buckets + 4 * depth) as u64;
    let endpoint_work = 2 * task.estimate().probe_bound * usage.intervals;
    // The remainder is derived-head probes and any bitmap installation.
    let head_probe_work = usage.work
        - scratch / 4
        - 2 * attempts
        - usage.physical_rows
        - usage.delta_visits
        - endpoint_work;
    drop(result);
    let exact = Limits {
        work: usage.work,
        ..wide
    };
    check(&task.execute(&pool, exact)?)?;
    for (limits, stop) in [
        (
            Limits {
                work: exact.work - 1,
                ..exact
            },
            Stop::Work,
        ),
        (
            Limits {
                bytes: exact.bytes - 1,
                ..wide
            },
            Stop::Bytes,
        ),
    ] {
        ensure!(
            task.execute(&pool, limits)
                .err()
                .context("expected refusal")?
                .reason
                == stop
        );
        ensure!(pool.live_bytes() == 0);
    }
    let first_pass_quote = task.estimate().bind.work;
    let mut sweep = Vec::new();
    if args.sweep {
        let upper = envelope.work_upper.context("finite fixture envelope")?;
        for (band, work) in [
            ("below_first_pass_quote", first_pass_quote - 1),
            ("first_pass_quote", first_pass_quote),
            ("half_reference", exact.work / 2),
            ("one_below_reference", exact.work - 1),
            ("reference", exact.work),
            ("twice_reference", exact.work * 2),
            ("envelope", upper),
        ] {
            let limits = Limits { work, ..exact };
            let (status, billed) = match task.execute(&pool, limits) {
                Ok(answer) => {
                    check(&answer)?;
                    ("complete", answer.usage().work)
                }
                Err(rejected) => (
                    match rejected.reason {
                        Stop::AdmissionWork => "admission_work",
                        Stop::Work => "work",
                        other => anyhow::bail!("unexpected result at {band}: {other:?}"),
                    },
                    rejected.usage.work,
                ),
            };
            ensure!(billed <= work && pool.live_bytes() == 0);
            if work >= exact.work {
                ensure!(
                    status == "complete",
                    "budget has a reference witness: {band}"
                );
            }
            sweep.push(json!({"band": band, "work": work, "status": status, "billed": billed}));
        }
    }
    println!(
        "{}",
        json!({
            "source_sha256":digest,"explicit_facts":stats.explicit_facts,
            "buckets":buckets,"extra_ids":args.extra_ids,"inferred_count":expected.len(),
            "term_count":engine.pack().term_count(),
            "occupied_residues":bucket_residues.len(),
            "max_objects_per_residue":bucket_residues.values().max(),
            "first_pass_quote":first_pass_quote,"budgets":sweep,
            "envelope":envelope,"usage":usage,"head_attempts":attempts,"head_probe_work":head_probe_work,
            "endpoint_work":endpoint_work,"prepare_ns":prepare_ns,"envelope_ns":envelope_ns,
            "execution_ns":execution_ns,"kernel":ontokiln::identity::kernel(),
        })
    );
    Ok(())
}
