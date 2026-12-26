//! Reproducible vertical scaling probe. Each JSON line survives a later stage failure.
use anyhow::{Context, Result, ensure};
use clap::Parser;
use ontokiln::{artifact, engine::OntologyEngine, identity};
use ontokiln_compiler::{
    v4::{BuildPhase, Source, prepare_sources},
    v4_materialize::Rule,
};
use ontokiln_pack::v4::View;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    fmt::Write as _,
    fs,
    io::{self, Write},
    path::Path,
    sync::atomic::{AtomicU64, Ordering},
    thread,
    time::{Duration, Instant},
};

#[derive(Parser)]
struct Args {
    /// Explicit triples. Ten-node chains, 100 triples per node.
    #[arg(long, default_value_t = 1_000_000)]
    facts: usize,
    /// Concurrent readers on the same engine.
    #[arg(long, default_value_t = 4)]
    readers: usize,
    /// Measure the identical RDF input without the two recursive rules.
    #[arg(long)]
    plain: bool,
    /// Exercise the in-memory path only. No delivery or reload checks.
    #[arg(long, conflicts_with = "serial_reload")]
    resident_only: bool,
    /// Drop the builder before describe and reload. Skips overlapping engines.
    #[arg(long)]
    serial_reload: bool,
    /// Optional Linux RSS guard. Stops the probe with exit code 3.
    #[arg(long)]
    rss_limit_mib: Option<u64>,
}

fn emit(v: Value) -> Result<()> {
    let mut out = io::stdout().lock();
    writeln!(out, "{v}")?;
    out.flush()?;
    Ok(())
}

fn rss() -> Option<u64> {
    let status = fs::read_to_string("/proc/self/status").ok()?;
    status.lines().find_map(|line| {
        line.strip_prefix("VmRSS:")?
            .split_whitespace()
            .next()?
            .parse()
            .ok()
    })
}

static PHASE_PEAK: AtomicU64 = AtomicU64::new(0);
static PEAK: AtomicU64 = AtomicU64::new(0);

fn stage<T>(name: &str, work: impl FnOnce() -> Result<T>) -> Result<T> {
    let before = rss();
    emit(json!({"start":name,"rss_kib":before}))?;
    PEAK.store(before.unwrap_or_default(), Ordering::Relaxed);
    let start = Instant::now();
    let result = work();
    let elapsed = start.elapsed().as_secs_f64() * 1000.;
    let after = rss();
    emit(
        json!({"end":name,"ms":elapsed,"success":result.is_ok(),"rss_kib":after,
        "sampled_peak_kib":after.map(|v|v.max(PEAK.load(Ordering::Relaxed)))}),
    )?;
    result
}

fn source(root: &Path, id: String, data: &str) -> Result<Source> {
    let path = root.join(&id);
    fs::write(&path, data)?;
    Ok(Source {
        document_id: id,
        path,
        format: "turtle".into(),
        base_iri: None,
        expected_sha256: format!("{:x}", Sha256::digest(data.as_bytes())),
    })
}

fn generate(root: &Path, nodes: usize) -> Result<Vec<Source>> {
    let mut sources = vec![];
    for first in (0..nodes).step_by(10_000) {
        let mut data = String::from("@prefix : <urn:scale:> .\n");
        for i in first..nodes.min(first + 10_000) {
            write!(data, ":n{i} ")?;
            let links = if i % 10 == 9 {
                100
            } else {
                write!(data, ":next :n{} ; ", i + 1)?;
                99
            };
            data.push_str(":ref ");
            for j in 1..=links {
                if j > 1 {
                    data.push(',');
                }
                write!(data, ":n{}", (i + j) % nodes)?;
            }
            data.push_str(" .\n");
        }
        sources.push(source(root, format!("{first}.ttl"), &data)?);
    }
    Ok(sources)
}

fn probe(engine: &OntologyEngine) -> Result<()> {
    let answer: Value = serde_json::from_slice(&engine.query(
        "PREFIX : <urn:scale:> SELECT ?o WHERE { :n0 :next+ ?o . :n0 :ref ?o } ORDER BY ?o",
        View::Closure,
    )?)?;
    let rows: Vec<_> = (1..10)
        .map(|i| json!({"o":{"type":"uri","value":format!("urn:scale:n{i}")}}))
        .collect();
    ensure!(
        answer == json!({"head":{"vars":["o"]},"results":{"bindings":rows}}),
        "path/join answer mismatch"
    );
    Ok(())
}

// One nine-edge target per sampled chain. Check the complete set of
// asserted edges and its source against the generator, independently of replay.
fn explanations(
    engine: &OntologyEngine,
    nodes: usize,
    rules: &[Rule],
    sources: &[Source],
) -> Result<()> {
    use ontokiln::engine::explain::{Explainer, Fact, Limits, Step};
    let prepared = stage("explain_prepare", || {
        Ok(Explainer::new(engine.pack(), rules)?)
    })?;
    let limits = Limits {
        max_steps: 18,
        // Eight joins, each fixed by a single incoming next edge, then one seed.
        max_visits: 2 * 8 + 1,
    };
    let fact = |from: usize, p: &str, to: usize| {
        Fact(
            None,
            format!("<urn:scale:n{from}>"),
            format!("<urn:scale:{p}>"),
            format!("<urn:scale:n{to}>"),
        )
    };
    let mut search = Vec::new();
    let mut replay = Vec::new();
    let count = (nodes / 10).min(101);
    for sample in 0..count {
        let start = 10 * (sample * (nodes / 10 - 1) / (count - 1));
        let goal = fact(start, "reach", start + 9);
        let proof = if sample == 0 {
            stage("explain_first", || Ok(prepared.explain(&goal, limits)?))?
        } else {
            let now = Instant::now();
            let proof = prepared.explain(&goal, limits)?;
            search.push(now.elapsed().as_nanos() as u64);
            proof
        };
        if sample == 0 {
            stage("replay_first", || {
                Ok(prepared.verify(&goal, &proof, limits.max_steps)?)
            })?;
        } else {
            let now = Instant::now();
            prepared.verify(&goal, &proof, limits.max_steps)?;
            replay.push(now.elapsed().as_nanos() as u64);
        }
        let src = &sources[start / 10_000];
        let mut expected: Vec<_> = (start..start + 9).map(|n| fact(n, "next", n + 1)).collect();
        for step in &proof.steps {
            if let Step::Asserted {
                fact,
                document_id,
                sha256,
            } = step
            {
                ensure!(
                    document_id == &src.document_id && sha256 == &src.expected_sha256,
                    "wrong leaf document"
                );
                let Some(index) = expected.iter().position(|f| f == fact) else {
                    anyhow::bail!("unrelated or duplicate leaf")
                };
                expected.swap_remove(index);
            }
        }
        ensure!(
            proof.steps.len() == 18 && expected.is_empty(),
            "incomplete nine-edge witness"
        );
    }
    let summarize = |mut ns: Vec<u64>| {
        ns.sort_unstable();
        json!({"p50":ns[(ns.len()-1)/2],"p95":ns[(ns.len()*95).div_ceil(100)-1]})
    };
    emit(
        json!({"witness_steps":18,"leaves":9,"warm_targets":count-1,"search_ns":summarize(search),"replay_ns":summarize(replay)}),
    )
}

fn main() -> Result<()> {
    ensure!(
        env!("ONTOKILN_BUILD_PROFILE") == "release"
            && env!("ONTOKILN_OPT_LEVEL") != "0"
            && !cfg!(debug_assertions),
        "use an optimized Release build"
    );
    let args = Args::parse();
    ensure!(
        (10_000..=1_000_000_000).contains(&args.facts) && args.facts.is_multiple_of(1000),
        "expected 10K..1B explicit triples in multiples of 1000"
    );
    ensure!((1..=256).contains(&args.readers), "expected 1..256 readers");
    let root = tempfile::tempdir()?;
    let nodes = args.facts / 100;
    let inferred = if args.plain { 0 } else { nodes / 10 * 45 };
    let profile = if args.plain {
        "no-rules-v1"
    } else {
        "datalog-v1"
    };
    let rules: Vec<Rule> = if args.plain {
        vec![]
    } else {
        serde_json::from_value(json!([
            {"rule_id":"seed","head":["?x","<urn:scale:reach>","?y"],"body":[["?x","<urn:scale:next>","?y"]]},
            {"rule_id":"expand","head":["?x","<urn:scale:reach>","?z"],"body":[["?x","<urn:scale:reach>","?y"],["?y","<urn:scale:next>","?z"]]}
        ]))?
    };
    emit(
        json!({"suite":"v4-chains/v1","kernel":identity::kernel(),"facts":args.facts,
        "expected_inferred":inferred,"profile":profile,"readers":args.readers,
        "available_parallelism":thread::available_parallelism()?.get(),"rayon_threads":std::env::var("RAYON_NUM_THREADS").ok(),
        "resident_only":args.resident_only,"serial_reload":args.serial_reload,"rss_limit_mib":args.rss_limit_mib,"sample_interval_ms":10,
        "host_mem_total_kib":fs::read_to_string("/proc/meminfo").ok().and_then(|s|s.split_whitespace().nth(1)?.parse::<u64>().ok())}),
    )?;
    ensure!(
        args.rss_limit_mib.is_none() || rss().is_some(),
        "RSS guard requires Linux procfs"
    );
    if rss().is_some() {
        let scratch = root.path().to_owned();
        let started = Instant::now();
        thread::spawn(move || {
            loop {
                if let Some(kib) = rss() {
                    PHASE_PEAK.fetch_max(kib, Ordering::Relaxed);
                    PEAK.fetch_max(kib, Ordering::Relaxed);
                    if args
                        .rss_limit_mib
                        .is_some_and(|m| kib >= m.saturating_mul(1024))
                    {
                        let _ = emit(
                            json!({"stop":"rss_limit","rss_kib":kib,"wall_ms":started.elapsed().as_secs_f64()*1000.}),
                        );
                        // exit() skips the normal TempDir destructor.
                        let _ = fs::remove_dir_all(&scratch);
                        std::process::exit(3);
                    }
                }
                thread::sleep(Duration::from_millis(10));
            }
        });
    }
    let sources = stage("generate", || generate(root.path(), nodes))?;
    let prepared = stage("prepare_sources", || prepare_sources(&sources))?;
    let (pack, stats) = stage("materialize_and_index", || {
        let mut current: Option<(&str, Instant)> = None;
        let mut events = Vec::with_capacity(6);
        let mut transition = |phase: Option<BuildPhase>, success: bool| {
            let at = Instant::now();
            let now = rss();
            let peak = PHASE_PEAK.swap(now.unwrap_or_default(), Ordering::Relaxed);
            if let Some((name, since)) = current.take() {
                events.push(emit(
                    json!({"phase_end":name,"ms":at.duration_since(since).as_secs_f64()*1000.,
                    "success":success,"rss_kib":now,"sampled_peak_kib":now.map(|v|v.max(peak))}),
                ));
            }
            if let Some(phase) = phase {
                let name = match phase {
                    BuildPhase::Normalize => "normalize",
                    BuildPhase::Materialize => "materialize",
                    BuildPhase::Pack => "compact_and_index",
                };
                events.push(emit(json!({"phase_start":name,"rss_kib":now})));
                current = Some((name, at));
            }
        };
        let built =
            prepared.build_observed(&[], profile, &rules, |phase| transition(Some(phase), true));
        transition(None, built.is_ok());
        for event in events {
            event?;
        }
        built
    })?;
    ensure!(
        stats.explicit_facts == args.facts
            && stats.inferred_facts == inferred
            && pack.quad_count() == args.facts + inferred
            && pack.metadata().fixpoint_reached
            && stats.fixpoint_iterations == if args.plain { 0 } else { 10 }
            && stats.executed_rule_evaluations == if args.plain { 0 } else { 30 },
        "closure mismatch: {stats:?}"
    );
    emit(
        json!({"explicit":stats.explicit_facts,"inferred":stats.inferred_facts,"closure":pack.quad_count(),"terms":pack.term_count(),"iterations":stats.fixpoint_iterations,"logical_pivots":stats.executed_rule_evaluations}),
    )?;
    let engine = stage("init", || OntologyEngine::from_pack(pack))?;
    if args.resident_only {
        stage("first_query", || probe(&engine))?;
        exercise(&engine, &args, root.path(), nodes, inferred)?;
        if !args.plain {
            explanations(&engine, nodes, &rules, &sources)?;
        }
        return emit(json!({"status":"pass","scope":"resident_only"}));
    }
    // Independent K2 prediction before opening the file. The generator
    // assigns one origin per explicit fact and none to derived facts.
    let pack = engine.pack();
    let terms = pack.term_count() as u64;
    let quads = pack.quad_count() as u64;
    let origins = args.facts as u64;
    let dictionary: u64 = pack.terms().iter().map(|s| s.len() as u64).sum();
    let metadata = serde_json::to_vec(pack.metadata())?.len() as u64;
    let predicted =
        52 + 56 + 8 * terms + 36 * quads + quads.div_ceil(8) + 4 * origins + dictionary + metadata;
    // K5/K6. This generator has distinct occurrences and no input
    // offset column. The two reads still cover every byte of the body.
    emit(json!({
        "compact_limit_bytes": 33 * quads + 8 * origins + 8,
        "indexed_payload_bytes": 36 * quads + quads.div_ceil(8) + 4 * origins + 8,
        "describe_hash_bytes": 3 * (predicted - 52) + 52,
        "manifest_reload_hash_bytes": 3 * (predicted - 52) + 104
    }))?;
    emit(
        json!({"predicted_pack_bytes":predicted, "terms":terms, "quads":quads,
                "origins":origins, "dictionary_bytes":dictionary, "metadata_bytes":metadata}),
    )?;
    stage("before_save", || probe(&engine))?;
    let path = root.path().join("data.pack");
    stage("save", || engine.save_pack(&path))?;
    let previous = if args.serial_reload {
        drop(engine);
        None
    } else {
        Some(engine)
    };
    let manifest = stage("describe", || {
        artifact::describe_pack(&path, &identity::kernel())
    })?;
    emit(json!({"inventory":manifest.pack}))?;
    ensure!(
        manifest.pack.bytes == predicted,
        "Pack file length differs from cost model"
    );
    let reload = if previous.is_some() {
        "verified_reload_with_old_engine"
    } else {
        "verified_serial_reload"
    };
    let loaded = stage(reload, || {
        OntologyEngine::load_pack_with_manifest(&path, &json!(manifest))
    })?;
    stage("first_query", || probe(&loaded))?;
    if let Some(engine) = previous {
        stage("old_engine_after_reload", || probe(&engine))?;
    }
    exercise(&loaded, &args, root.path(), nodes, inferred)?;
    stage("governed", || governed(&loaded, nodes as u64))?;
    if !args.plain {
        if args.facts == 100_000_000 {
            stage("grouped_admission", || grouped_admission(&loaded, nodes))?;
        }
        explanations(&loaded, nodes, &rules, &sources)?;
    }
    emit(
        json!({"status":"pass","scope":if args.serial_reload { "serial_reload" } else { "overlapping_reload" }}),
    )
}

// Same BGP on both sides of an exact byte boundary. A second query puts
// two broad patterns before a selective anchor. Check the plan and the
// independent cardinalities, then derive the first chain to a fixpoint.
fn governed(engine: &OntologyEngine, nodes: u64) -> Result<()> {
    use ontokiln::engine::governed::{Choice, Governor, Limits, query, rules};
    let edges = 9 * (nodes / 10);
    let bytes = 24 * edges;
    let work = 200 * nodes;
    let pool = Governor::new(bytes);
    let request = query(
        engine,
        "PREFIX : <urn:scale:> SELECT (COUNT(*) AS ?n) WHERE { ?s :next ?mid . ?mid :next ?end }",
        View::Closure,
    )?;
    let limits = Limits { work, bytes };
    let hash = stage("governed_hash", || Ok(request.execute(&pool, limits)?))?;
    ensure!(
        hash.choice() == Choice::Hash && hash.count() == 8 * (nodes / 10),
        "hash mismatch"
    );
    let measured = hash.usage();
    // Keep the answer alive: a concurrent zero-scratch COUNT must replan.
    let bind = stage("governed_bind", || Ok(request.execute(&pool, limits)?))?;
    ensure!(
        bind.choice() == Choice::Bind && bind.count() == hash.count(),
        "bind mismatch"
    );
    ensure!(
        measured.work < bind.usage().work
            && measured.reserved_bytes == bytes
            && bind.usage().reserved_bytes == 0,
        "workspace mismatch"
    );
    ensure!(
        request.estimate().choose(Limits {
            work,
            bytes: bytes - 1
        }) == Ok(Choice::Bind),
        "wrong budget boundary"
    );
    emit(
        json!({"governed_edges":edges,"hash_bytes":measured.peak_bytes,"hash_count":hash.count(),
        "bind_count":bind.count(),"bind_work":bind.usage().work,"hash_work":measured.work,
        "hash_scans":measured.physical_rows,"bind_scans":bind.usage().physical_rows,
        "probe_bound":request.estimate().probe_bound}),
    )?;
    drop((hash, bind));
    ensure!(pool.live_bytes() == 0, "retained lease");

    distinct_queries(engine, nodes, edges, work)?;
    stage("filter_and_sample", || {
        filter_and_sample(engine, edges, work)
    })?;
    let narrow = query(
        engine,
        "PREFIX : <urn:scale:> SELECT ?v WHERE { ?x :ref ?v . ?x :next ?y . :n0 :next ?y }",
        View::Closure,
    )?;
    let answer = narrow.execute(
        &pool,
        Limits {
            work: 1024,
            bytes: 400,
        },
    )?;
    ensure!(
        narrow.estimate().bind.steps[0][0].atom == 2
            && answer.count() == 99
            && answer.usage().physical_rows == 101,
        "anchor mismatch"
    );
    let got: BTreeSet<_> = answer
        .rows()
        .map(|r| narrow.term(r[0]).unwrap().to_owned())
        .collect();
    ensure!(
        got == (1..100).map(|j| format!("<urn:scale:n{j}>")).collect(),
        "wrong indexed rows"
    );
    let program: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"start","body":[["<urn:scale:n0>","<urn:scale:next>","?y"]],"head":["<urn:scale:n0>","<urn:scale:seen>","?y"]},
        {"rule_id":"step","body":[["<urn:scale:n0>","<urn:scale:seen>","?x"],["?x","<urn:scale:next>","?y"]],"head":["<urn:scale:n0>","<urn:scale:seen>","?y"]}
    ]))?;
    let task = rules(engine, View::Asserted, &program)?;
    let inferred = task.execute(
        &pool,
        Limits {
            work: 4096,
            bytes: 256,
        },
    )?;
    let hits: BTreeSet<_> = inferred
        .facts()
        .map(|q| task.term(q[3]).unwrap().to_owned())
        .collect();
    ensure!(
        hits == (1..10).map(|j| format!("<urn:scale:n{j}>")).collect(),
        "governed rule mismatch"
    );
    emit(
        json!({"anchor_reads":answer.usage().physical_rows,"anchor_rows":answer.count(),
        "governed_derived":inferred.count(),"governed_rounds":inferred.usage().rounds,
        "rule_peak_bytes":inferred.usage().peak_bytes,"rule_work":inferred.usage().work}),
    )
}

// Every nonterminal node contributes one 99-row block. Check the decoded
// IDs against the generator, without materializing the expanded answer.
fn projection_blocks(engine: &OntologyEngine, edges: u64, work: u64) -> Result<()> {
    use ontokiln::engine::governed::{Choice, Governor, Limits, Stop, query};
    let task = query(
        engine,
        "PREFIX : <urn:scale:> SELECT ?s WHERE { ?s :next ?mid . ?s :ref ?v }",
        View::Closure,
    )?;
    let bytes = edges * 12;
    let pool = Governor::new(bytes);
    let plan = &task.estimate().bind;
    ensure!(plan.grouped && plan.estimated_bytes == bytes);
    let short = task
        .execute(
            &pool,
            Limits {
                bytes: bytes - 1,
                work,
            },
        )
        .err()
        .context("short block budget accepted")?;
    ensure!(short.reason == Stop::AdmissionBytes && short.usage.work == 0);
    let answer = task.execute(&pool, Limits { bytes, work })?;
    let u = answer.usage();
    ensure!(answer.choice() == Choice::Bind && answer.count() == 99 * edges);
    ensure!(u.peak_bytes == bytes && u.reserved_bytes == bytes && u.work == work);
    let mut seen = vec![false; (edges / 9 * 10) as usize];
    let mut rows = answer.rows();
    for _ in 0..edges {
        let row = rows.next().context("missing block")?;
        ensure!(row.len() == 1);
        let id: usize = task
            .term(row[0])
            .and_then(|t| t.strip_prefix("<urn:scale:n"))
            .and_then(|t| t.strip_suffix('>'))
            .context("invalid subject")?
            .parse()?;
        ensure!(id < seen.len() && id % 10 != 9 && !seen[id]);
        seen[id] = true;
        ensure!(
            (1..99).all(|_| rows.next() == Some(row)),
            "incorrect block length"
        );
    }
    ensure!(rows.next().is_none());
    drop(rows);
    drop(answer);
    ensure!(pool.live_bytes() == 0);
    emit(
        json!({"block_rows":u.solutions,"block_quote":plan.estimated_bytes,
        "block_peak":u.peak_bytes,"block_reserved":u.reserved_bytes,
        "block_live":pool.live_bytes(),"block_work":u.work}),
    )
}

// For one chain, the two :next patterns give nine roots. The :reach
// patterns produce 9+...+1 partial matches and 9²+...+1² complete rows.
fn grouped_admission(engine: &OntologyEngine, nodes: usize) -> Result<()> {
    use ontokiln::engine::governed::{Choice, Governor, Limits, Stop, query};
    let task = query(
        engine,
        "PREFIX : <urn:scale:> SELECT ?s WHERE { ?s :next ?a . ?s :next ?b . ?s :reach ?c . ?s :reach ?d }",
        View::Closure,
    )?;
    let chains = nodes as u64 / 10;
    let (edges, partial, expected) = (9 * chains, 45 * chains, 285 * chains);
    let facts = 1045 * chains;
    let endpoints = 2 * (1 + u64::from((facts - 1).ilog2() + 1));
    let work = endpoints * (1 + 2 * edges + partial) + 2 * edges + partial + 2 * expected;
    let bytes = 12 * edges;
    let pool = Governor::new(bytes);
    let estimate = &task.estimate().bind;
    ensure!(estimate.grouped && estimate.work > work);
    let limits = Limits { bytes, work };
    let answer = task.execute(&pool, limits)?;
    let used = answer.usage();
    ensure!(
        answer.choice() == Choice::Bind
            && answer.retried_from().is_none()
            && answer.count() == expected
            && used.work == work
            && used.peak_bytes == bytes
            && used.reserved_bytes == bytes
    );
    let mut seen = vec![false; nodes];
    let mut rows = answer.rows();
    for _ in 0..edges {
        let row = rows.next().context("missing reach block")?;
        let subject: usize = task
            .term(row[0])
            .and_then(|term| term.strip_prefix("<urn:scale:n"))
            .and_then(|term| term.strip_suffix('>'))
            .context("invalid reach subject")?
            .parse()?;
        ensure!(subject < nodes && subject % 10 != 9 && !seen[subject]);
        seen[subject] = true;
        let reach = 9 - subject % 10;
        ensure!((1..reach * reach).all(|_| rows.next() == Some(row)));
    }
    ensure!(rows.next().is_none());
    drop(rows);
    drop(answer);
    ensure!(pool.live_bytes() == 0);
    let low = task
        .execute(
            &pool,
            Limits {
                work: work - 1,
                ..limits
            },
        )
        .err()
        .context("insufficient work completed")?;
    ensure!(low.reason == Stop::Work && low.usage.work == work - 1 && pool.live_bytes() == 0);
    let short = task
        .execute(
            &pool,
            Limits {
                bytes: bytes - 1,
                ..limits
            },
        )
        .err()
        .context("insufficient workspace admitted")?;
    ensure!(
        short.reason == Stop::AdmissionBytes && short.usage.work == 0 && pool.live_bytes() == 0
    );
    emit(
        json!({"admission_rows":expected,"admission_quote":estimate.work,"admission_work":used.work,
        "admission_peak":used.peak_bytes,"admission_low_work":low.usage.work,
        "admission_low_bytes_work":short.usage.work,"admission_live":pool.live_bytes()}),
    )
}

fn filter_and_sample(engine: &OntologyEngine, edges: u64, work: u64) -> Result<()> {
    use ontokiln::engine::governed::{Access, Choice, Governor, Limits, Stop, query};
    let pool = Governor::new(0);
    // Only node zero is required. Its 99 refs form a single SPO interval.
    let direct = query(
        engine,
        "PREFIX : <urn:scale:> SELECT (COUNT(*) AS ?n) WHERE { ?s :ref ?v FILTER(?s=:n0 && isIRI(?v)) }",
        View::Closure,
    )?;
    let forecast = direct.estimate();
    let limits = Limits {
        bytes: 0,
        work: forecast.bind.work,
    };
    ensure!(forecast.pinned_variables == 1 && forecast.bind.steps[0][0].access == Access::Spo);
    ensure!(
        forecast.choose(Limits {
            work: limits.work - 1,
            ..limits
        }) == Err(Stop::AdmissionWork)
    );
    let a = direct.execute(&pool, limits)?;
    ensure!(a.count() == 99 && a.usage().work == limits.work);

    // Preserve only missing successors. An outer FILTER must not turn
    // a successful right match into an OPTIONAL miss.
    let last = query(
        engine,
        "PREFIX : <urn:scale:> SELECT (COUNT(*) AS ?n) WHERE { ?s :next ?mid OPTIONAL { ?mid :next ?end } FILTER(!BOUND(?end)) }",
        View::Closure,
    )?;
    let b = last.execute(&pool, Limits { bytes: 0, work })?;
    ensure!(b.count() == edges / 9 && b.usage().solutions == edges && pool.live_bytes() == 0);
    // Every subject with :next has exactly 99 :ref rows, independently
    // of the Pack's global ratio and the position in the index.
    let stat = query(
        engine,
        "PREFIX : <urn:scale:> SELECT (COUNT(*) AS ?n) WHERE { ?s :next ?mid . ?s :ref ?v }",
        View::Closure,
    )?;
    let sample = stat.estimate().bind.steps[0][1]
        .sample
        .context("missing fanout sample")?;
    ensure!(sample.probes == 32 && sample.total_width == 32 * 99);
    // Execute the whole batch, not just the quote. Every :next subject
    // contributes 99 :ref rows. The two endpoint probes still apply per key.
    let bound = Limits {
        bytes: 0,
        work: stat.estimate().bind.work,
    };
    let low = stat
        .execute(
            &pool,
            Limits {
                work: bound.work - 1,
                ..bound
            },
        )
        .err()
        .context("underpriced batch admitted")?;
    ensure!(low.reason == Stop::AdmissionWork && low.usage.work == 0);
    let count = stat.execute(&pool, bound)?;
    ensure!(count.count() == 99 * edges && count.usage().work == bound.work);
    projection_blocks(engine, edges, bound.work)?;
    let three = query(
        engine,
        "PREFIX : <urn:scale:> SELECT (COUNT(*) AS ?n) WHERE { ?s :next ?a . ?a :next ?b . ?b :next ?c }",
        View::Closure,
    )?;
    let tables = Governor::new(3 * 24 * edges);
    let f = three.estimate();
    let all = three.execute(
        &tables,
        Limits {
            work,
            bytes: 48 * edges,
        },
    )?;
    ensure!(all.choice() == Choice::Hash);
    // Only one more build fits. Binding every hop exceeds the work budget.
    let limit = Limits {
        work: f.bind.work - 1,
        bytes: 48 * edges,
    };
    let partial = three.execute(&tables, limit)?;
    ensure!(
        matches!(partial.choice(), Choice::Hybrid(_))
            && partial.count() == all.count()
            && partial.count() == 7 * (edges / 9)
            && tables.live_bytes() == 72 * edges
    );
    let hybrid_count = partial.count();
    let u = partial.usage();
    let busy = three
        .execute(&tables, limit)
        .err()
        .context("expected a busy pool")?;
    ensure!(busy.reason == Stop::Busy && busy.usage.work == 0);
    drop((all, partial));
    ensure!(tables.live_bytes() == 0);
    emit(
        json!({"batch_count":count.count(),"batch_reads":count.usage().physical_rows,
        "batch_work":count.usage().work,"batch_quote":bound.work,"batch_peak":count.usage().peak_bytes,
        "hybrid_count":hybrid_count,"hybrid_peak":u.peak_bytes,"hybrid_work":u.work,
        "hybrid_cap":limit.work,"hybrid_live":tables.live_bytes()}),
    )?;
    emit(
        json!({"pinned_refs":a.count(),"pin_reads":a.usage().physical_rows,
        "pin_ops":a.usage().filter_ops,"pin_work":a.usage().work,
        "filter_misses":b.count(),"filter_ops":b.usage().filter_ops,"filter_work":b.usage().work,
        "sample_probes":sample.probes,"sample_total":sample.total_width,
        "sample_peak":sample.max_width,"sample_fanout":sample.fanout,
        "sample_rows":stat.estimate().bind.estimated_rows}),
    )
}

// The same request first uses a compact bitmap, then must do without
// any heap scratch while the first answer still owns the whole pool.
fn distinct_queries(engine: &OntologyEngine, nodes: u64, edges: u64, work: u64) -> Result<()> {
    use ontokiln::engine::governed::{Choice, Governor, Limits, Reduction, Stop, query};
    let bytes = (engine.pack().term_count() as u64 + 1).div_ceil(32) * 4;
    let pool = Governor::new(bytes);
    let limits = Limits { work, bytes };
    let subjects = query(
        engine,
        "PREFIX : <urn:scale:> SELECT (COUNT(DISTINCT ?s) AS ?n) WHERE { ?s :next ?mid }",
        View::Closure,
    )?;
    let indexed = stage("distinct_index", || Ok(subjects.execute(&pool, limits)?))?;
    let ordered = stage("distinct_ordered", || Ok(subjects.execute(&pool, limits)?))?;
    let dense = indexed.usage();
    let scan = ordered.usage();
    ensure!(
        indexed.choice() == Choice::Bind
            && indexed.reduction() == Reduction::Bitmap
            && indexed.count() == edges
            && dense.reserved_bytes == bytes
            && dense.peak_bytes == bytes,
        "indexed DISTINCT mismatch"
    );
    ensure!(
        ordered.choice() == Choice::Ordered
            && ordered.reduction() == Reduction::Runs
            && ordered.count() == edges
            && scan.reserved_bytes == 0
            && dense.work < scan.work,
        "ordered DISTINCT mismatch"
    );
    ensure!(
        subjects.estimate().choose(Limits {
            bytes: bytes - 1,
            work
        }) == Ok(Choice::Ordered)
            && subjects.estimate().choose(Limits {
                bytes: 0,
                work: scan.work - 1
            }) == Err(Stop::AdmissionWork),
        "ordered DISTINCT budget boundary"
    );
    let (indexed_count, ordered_count) = (indexed.count(), ordered.count());
    drop((ordered, indexed));
    ensure!(pool.live_bytes() == 0, "DISTINCT lease retained");
    let two = query(
        engine,
        "PREFIX : <urn:scale:> SELECT (COUNT(DISTINCT ?end) AS ?n) WHERE { ?s :next ?mid OPTIONAL { ?mid :next ?end } }",
        View::Closure,
    )?;
    let optional = stage("optional_distinct", || Ok(two.execute(&pool, limits)?))?;
    let measured = optional.usage();
    ensure!(
        optional.count() == 8 * (nodes / 10)
            && optional.choice() == Choice::Bind
            && optional.reduction() == Reduction::Bitmap
            && measured.optional_probes == edges
            && measured.solutions == edges
            && measured.optional_misses == nodes / 10
            && measured.distinct_probes == edges
            && measured.reserved_bytes == bytes,
        "OPTIONAL DISTINCT mismatch"
    );
    emit(
        json!({"unique_subjects":indexed_count,"ordered_subjects":ordered_count,
        "bitmap_bytes":dense.peak_bytes,"ordered_bytes":scan.peak_bytes,
        "indexed_work":dense.work,"ordered_work":scan.work,"ordered_reads":scan.physical_rows,
        "optional_rows":measured.solutions,"optional_misses":measured.optional_misses,
        "unique_ends":optional.count(),"optional_bytes":measured.peak_bytes,
        "optional_work":measured.work}),
    )
}

fn exercise(
    loaded: &OntologyEngine,
    args: &Args,
    root: &Path,
    nodes: usize,
    inferred: usize,
) -> Result<()> {
    for _ in 0..3 {
        stage("hot_query", || probe(loaded))?;
    }
    stage("concurrent_queries", || {
        let barrier = std::sync::Barrier::new(args.readers);
        thread::scope(|scope| {
            let jobs: Vec<_> = (0..args.readers)
                .map(|_| {
                    scope.spawn(|| {
                        barrier.wait();
                        probe(loaded)
                    })
                })
                .collect();
            for job in jobs {
                job.join()
                    .map_err(|_| anyhow::anyhow!("reader panicked"))??;
            }
            Ok(())
        })
    })?;
    stage("inferred_query", || {
        let answer: Value = serde_json::from_slice(&loaded.query(
            "SELECT (COUNT(*) AS ?n) WHERE { ?s <urn:scale:reach> ?o }",
            View::Inferred,
        )?)?;
        ensure!(
            answer["results"]["bindings"]
                == json!([{"n":{"type":"literal","datatype":"http://www.w3.org/2001/XMLSchema#integer","value":inferred.to_string()}}]),
            "wrong inferred answer: {answer}"
        );
        Ok(())
    })?;
    let shapes = [source(
        root,
        "shape.ttl".into(),
        r#"@prefix sh: <http://www.w3.org/ns/shacl#> .
      @prefix : <urn:scale:> .
      :S a sh:NodeShape ; sh:targetSubjectsOf :next ; sh:property :P .
      :P sh:path :next ; sh:minCount 1 ; sh:maxCount 1 ."#,
    )?];
    let selected = BTreeSet::from(["<urn:scale:S>".to_owned()]);
    for (stage_name, focus, targets) in [
        ("shacl_focus", Some("<urn:scale:n0>"), 1),
        ("shacl_full", None, nodes / 10 * 9),
    ] {
        stage(stage_name, || {
            let report = loaded.validate_shape_sources(&shapes, Some(&selected), focus, 64)?;
            ensure!(
                report["conforms"] == true
                    && report["violations"] == 0
                    && report["report"]["target_count"] == targets,
                "unexpected SHACL result"
            );
            Ok(())
        })?;
    }
    Ok(())
}
