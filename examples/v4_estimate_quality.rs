//! Fixed estimator and admission cases with graph-generator oracles.
use anyhow::{Context, Result, ensure};
use clap::{Parser, ValueEnum};
use ontokiln::engine::{
    OntologyEngine,
    governed::{self, Answer, Governor, Limits, Prepared, Stop},
};
use ontokiln_compiler::{v4::Source, v4_materialize::Rule};
use ontokiln_pack::v4::{DEFAULT_GRAPH, View::Closure};
use serde_json::json;
use sha2::{Digest, Sha256};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;
use std::{collections::BTreeMap, fmt::Write as _, fs};

const PREFIX: &str = "PREFIX : <urn:estimate:>";
const WIDE: u64 = 1_000_000;
const DEEP: usize = 4_096;

#[derive(Parser)]
struct Args {
    #[arg(long, value_enum)]
    deep: Option<NodeOrder>,
    #[arg(long, conflicts_with = "deep")]
    wide_head: bool,
    #[arg(long, conflicts_with_all = ["deep", "wide_head"])]
    correlation_skew: bool,
    #[arg(long, conflicts_with_all = ["deep", "wide_head", "correlation_skew"])]
    orders_pack: Option<PathBuf>,
}

#[derive(Clone, Copy, ValueEnum)]
enum NodeOrder {
    Padded,
    MixedWidth,
    Zigzag,
}

impl NodeOrder {
    fn width(self) -> usize {
        match self {
            Self::Padded | Self::Zigzag => 5,
            Self::MixedWidth => 3,
        }
    }

    fn label(self, i: usize) -> usize {
        match self {
            Self::Zigzag if i % 2 == 1 => DEEP - i / 2,
            Self::Zigzag => i / 2,
            _ => i,
        }
    }
}

#[derive(Default)]
struct Outcomes {
    complete: usize,
    admission_work: usize,
    admission_bytes: usize,
    stopped_work: Vec<u64>,
    stopped_bytes: Vec<u64>,
    reference_feasible: usize,
    complete_with_reference: usize,
    witnessed_rejections: usize,
    quote_stops: usize,
}

fn name(family: &str, i: usize) -> String {
    format!("<urn:estimate:{family}{i:03}>")
}

fn node(i: usize, width: usize) -> String {
    format!("<urn:estimate:n{i:0width$}>")
}

fn dataset(deep: Option<NodeOrder>) -> String {
    let mut graph = String::from("@prefix : <urn:estimate:> .\n");
    for i in 0..128 {
        let key = i % 8;
        let leaf = (key + i / 8) % 16;
        writeln!(
            graph,
            ":r{i:03} :key :k{key:03} . :r{i:03} :direct :v{leaf:03} ."
        )
        .unwrap();
    }
    for k in 0..8 {
        for j in 0..degree(k) {
            writeln!(graph, ":k{k:03} :leaf :v{j:03} .").unwrap();
        }
    }
    // Unreachable leaf rows make :key the first scan while preserving the
    // oracle. They also exercise the gap between raw width and bound fanout.
    for j in 0..128 {
        writeln!(graph, ":other :leaf :unused{j:03} .").unwrap();
    }
    let width = deep.map_or(3, NodeOrder::width);
    let chains = [(12, "short"), (48, "medium"), (128, "long")];
    for (length, pred) in chains.into_iter().chain(deep.map(|_| (DEEP, "deep"))) {
        for i in 0..length {
            let (from, to) = match deep {
                Some(order) if pred == "deep" => (order.label(i), order.label(i + 1)),
                _ => (i, i + 1),
            };
            writeln!(graph, ":n{from:0width$} :{pred} :n{to:0width$} .").unwrap();
        }
    }
    graph
}

fn skew_key(root: usize) -> usize {
    if root < 384 { 0 } else { 1 + (root - 384) / 19 }
}

fn correlation_data() -> String {
    let mut graph = String::from("@prefix : <urn:estimate:> .\n");
    let entry = |root| {
        let key = skew_key(root);
        (key, root % (128 >> key))
    };
    for root in 0..512 {
        let (key, leaf) = entry(root);
        let (other, shifted) = entry((root + 256) % 512);
        writeln!(
            graph,
            ":r{root:03} :key :k{key:02} ; :aligned :v{key:02}_{leaf:03} ; :shifted :v{other:02}_{shifted:03} ."
        )
        .unwrap();
    }
    for key in 0..8 {
        for leaf in 0..(128 >> key) {
            writeln!(graph, ":k{key:02} :leaf :v{key:02}_{leaf:03} .").unwrap();
        }
    }
    for leaf in 0..512 {
        writeln!(graph, ":unreachable :leaf :unused{leaf:03} .").unwrap();
    }
    graph
}

fn correlation_skew(out: &mut impl Write, engine: &OntologyEngine) -> Result<()> {
    let mut outcomes = Outcomes::default();
    for (predicate, expected) in [("aligned", 512), ("shifted", 256)] {
        let query = format!(
            "{PREFIX} SELECT (COUNT(*) AS ?n) WHERE {{
                ?r :key ?k . ?k :leaf ?v . ?r :{predicate} ?v
            }}"
        );
        let task = governed::query(engine, &query, Closure)?;
        for bytes in [0, WIDE] {
            observe(out, &mut outcomes, predicate, &task, bytes, |answer| {
                check_count(answer, expected)
            })?;
        }
        let terminal_sample = task.estimate().bind.steps[0]
            .last()
            .and_then(|step| step.sample);
        ensure!(
            terminal_sample.is_some_and(|sample| sample.probes == 32),
            "correlation skew must price the terminal lookup from 32 probes"
        );
    }
    summarize(out, outcomes)
}

fn wide_head_data() -> String {
    let mut graph = String::from(concat!(
        "@prefix : <urn:head-interval:> .\n",
        ":root :seed :present, :named, :new .\n",
        ":root :retained :present .\n",
    ));
    for i in 1..=8 {
        writeln!(graph, ":g{i:02} {{ :root :retained :present, :named . }}").unwrap();
    }
    for i in 0..100_000 {
        writeln!(graph, ":f{i:06} :noise :value .").unwrap();
    }
    graph
}

fn wide_head(out: &mut impl Write, engine: &OntologyEngine) -> Result<()> {
    const ROOT: &str = "<urn:head-interval:root>";
    const SEED: &str = "<urn:head-interval:seed>";
    const HEAD: &str = "<urn:head-interval:retained>";
    const NAMED: &str = "<urn:head-interval:g01>";
    const HEAD_ROWS: u64 = 17;
    let rules: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"default","head":[ROOT,HEAD,"?v"],"body":[[ROOT,SEED,"?v"]]},
        {"rule_id":"named","head":[NAMED,ROOT,HEAD,"?v"],"body":[[ROOT,SEED,"?v"]]}
    ]))?;
    let start = Instant::now();
    let task = governed::rules(engine, Closure, &rules)?;
    let prepare_ms = start.elapsed().as_secs_f64() * 1_000.0;
    let forecast = task.estimate();
    let scratch = forecast.bind.scratch_bytes;
    let limits = Limits {
        bytes: scratch + 6 * 20,
        work: u64::MAX,
    };
    let envelope = task.envelope(limits).expect("wide head envelope");
    ensure!(envelope.choice == governed::Choice::Bind && !forecast.recursive);
    // The two identical three-row bodies supply six heads. All 17 physical
    // head rows are possible across their fixed SPO prefix. Six attempts
    // fit the lease and can inspect at most 0 + 1 + 2 + 3 + 4 + 5 retained rows.
    let endpoints = 2 * forecast.probe_bound;
    let bound = scratch / 4 + 2 * (endpoints + 3) + 6 * (2 + endpoints + HEAD_ROWS) + 15;
    let upper = envelope.work_upper.context("wide head envelope overflow")?;
    ensure!(
        upper >= bound,
        "wide head Pack interval underquoted: {upper} < {bound}"
    );

    const REPEATS: u32 = 100_000;
    let start = Instant::now();
    for _ in 0..REPEATS {
        let estimate = std::hint::black_box(&task)
            .envelope(std::hint::black_box(limits))
            .expect("wide head envelope");
        std::hint::black_box(estimate);
    }
    let envelope_ns = start.elapsed().as_secs_f64() * 1e9 / f64::from(REPEATS);
    let check = |answer: &Answer<'_, '_>| -> Result<()> {
        let actual: Vec<_> = answer
            .facts()
            .map(|[g, s, p, o]| {
                ensure!(task.term(s) == Some(ROOT) && task.term(p) == Some(HEAD));
                Ok((task.term(g), task.term(o)))
            })
            .collect::<Result<_>>()?;
        ensure!(
            actual
                == [
                    (None, Some("<urn:head-interval:named>")),
                    (None, Some("<urn:head-interval:new>")),
                    (Some(NAMED), Some("<urn:head-interval:new>"))
                ]
        );
        Ok(())
    };
    let pool = Governor::new(limits.bytes);
    let answer = task.execute(&pool, limits)?;
    check(&answer)?;
    let usage = answer.usage();
    ensure!(usage.work <= upper && usage.peak_bytes == scratch + 3 * 20);
    drop(answer);
    let exact = Limits {
        work: usage.work,
        bytes: usage.peak_bytes,
    };
    let tight = task.envelope(exact).expect("exact wide head envelope");
    let answer = task.execute(&pool, exact)?;
    check(&answer)?;
    let tight_usage = answer.usage();
    ensure!(
        tight.choice == governed::Choice::Bind
            && answer.choice() == tight.choice
            && tight.reservation == exact.bytes
            && tight_usage.reserved_bytes == exact.bytes
            && tight_usage.peak_bytes == exact.bytes
            && tight_usage.work == exact.work
            && tight.work_upper.is_some_and(|bound| exact.work <= bound)
    );
    drop(answer);
    for (cap, reason) in [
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
                ..exact
            },
            Stop::Bytes,
        ),
        (
            Limits {
                bytes: scratch,
                ..exact
            },
            Stop::Bytes,
        ),
        (
            Limits {
                bytes: scratch - 1,
                ..exact
            },
            Stop::AdmissionBytes,
        ),
        (
            Limits {
                work: forecast.bind.work - 1,
                ..exact
            },
            Stop::AdmissionBytes,
        ),
    ] {
        let error = task
            .execute(&pool, cap)
            .err()
            .context("expected wide head refusal")?;
        ensure!(
            error.reason == reason,
            "wide head boundary ({}, {}) expected {:?}, got {:?}",
            cap.bytes,
            cap.work,
            reason,
            error.reason
        );
        ensure!(
            error.usage.peak_bytes <= error.usage.reserved_bytes
                && error.usage.reserved_bytes <= cap.bytes
                && error.usage.work <= cap.work
                && pool.live_bytes() == 0
        );
    }

    let shared = Governor::new(2 * exact.bytes);
    let first = task.execute(&shared, exact)?;
    let second = task.execute(
        &shared,
        Limits {
            bytes: limits.bytes,
            ..exact
        },
    )?;
    check(&first)?;
    check(&second)?;
    ensure!(second.usage().reserved_bytes == exact.bytes && shared.live_bytes() == 2 * exact.bytes);
    drop((first, second));
    ensure!(shared.live_bytes() == 0);

    let crowded = Governor::new(exact.bytes + scratch - 1);
    let first = task.execute(&crowded, exact)?;
    let denied = task
        .execute(&crowded, limits)
        .err()
        .context("expected busy governor")?;
    ensure!(
        denied.reason == Stop::Busy
            && denied.usage.work == 0
            && crowded.live_bytes() == exact.bytes
    );
    drop(first);
    ensure!(crowded.live_bytes() == 0);

    writeln!(
        out,
        "{}",
        json!({
            "case": "wide_head_pack", "head_physical_rows": HEAD_ROWS, "prepare_ms": prepare_ms,
            "envelope_ns": envelope_ns, "envelope": envelope, "usage": usage,
            "first_round_work": forecast.bind.work, "tight_envelope": tight, "tight_usage": tight_usage,
        })
    )?;
    Ok(())
}

fn degree(key: usize) -> usize {
    [16, 12, 8, 5, 3, 2, 1, 0][key]
}

fn check_count(answer: &Answer<'_, '_>, count: u64) -> Result<()> {
    ensure!(answer.count() == count && answer.rows().next().is_none());
    Ok(())
}

fn check_roots(answer: &Answer<'_, '_>) -> Result<()> {
    let mut actual = BTreeMap::new();
    for row in answer.rows() {
        let [root] = row else {
            anyhow::bail!("wrong projected width")
        };
        let term = answer.prepared().term(*root).context("unknown root")?;
        *actual.entry(term).or_insert(0) += 1;
    }
    let expected: BTreeMap<_, _> = (0..128)
        .map(|i| (name("r", i), degree(i % 8).pow(2)))
        .filter(|(_, n)| *n > 0)
        .collect();
    ensure!(
        actual
            .iter()
            .map(|(&k, &v)| (k, v))
            .eq(expected.iter().map(|(k, &v)| (k.as_str(), v)))
    );
    ensure!(answer.count() == expected.values().sum::<usize>() as u64);
    Ok(())
}

fn check_chain(
    answer: &Answer<'_, '_>,
    length: usize,
    graph: Option<&str>,
    pred: &str,
    node_at: impl Fn(usize) -> String,
) -> Result<()> {
    let result: Vec<_> = answer.facts().collect();
    ensure!(answer.count() == length as u64 && result.len() == length);
    let term = |id| answer.prepared().term(id);
    let root = node_at(0);
    for (i, &[g, s, p, o]) in result.iter().enumerate() {
        ensure!(
            (g == DEFAULT_GRAPH || term(g).is_some())
                && term(g) == graph
                && term(s) == Some(root.as_str())
                && term(p) == Some(pred)
                && term(o) == Some(node_at(i + 1).as_str())
        );
    }
    Ok(())
}

fn check_orders(answer: &Answer<'_, '_>, expected: &[[String; 3]]) -> Result<()> {
    let mut rows = Vec::with_capacity(expected.len());
    let term = |id| answer.prepared().term(id).context("unknown order binding");
    for row in answer.rows() {
        let [order, customer, region] = row else {
            anyhow::bail!("wrong order projection width");
        };
        rows.push([term(*order)?, term(*customer)?, term(*region)?]);
    }
    rows.sort_unstable();
    ensure!(
        answer.count() == expected.len() as u64
            && rows.into_iter().eq(expected
                .iter()
                .map(|row| row.each_ref().map(String::as_str))),
        "order join differs from the generator oracle"
    );
    Ok(())
}

fn order_join_matrix(out: &mut impl Write, path: &Path) -> Result<()> {
    const NS: &str = "urn:ontokiln:kernel-bench:";
    const RECORDS: usize = 9_999;
    let engine = OntologyEngine::load_pack(path)?;
    ensure!(
        engine.pack().quad_count() == 186_240,
        "expected the 100K orders Pack"
    );
    writeln!(
        out,
        "{}",
        json!({"suite":"v4-estimate-orders/v1","quads":engine.pack().quad_count(),
            "kernel":ontokiln::identity::kernel()})
    )?;
    let mut outcomes = Outcomes::default();
    let mut missing = 0;
    for region in 0..8 {
        let region_term = format!("<{NS}region/{region}>");
        for segment in 0..5 {
            let case = format!("region_{region}_segment_{segment}");
            let query = format!(
                "PREFIX b: <{NS}> SELECT ?order ?customer ?region WHERE {{
                  ?order b:customer ?customer .
                  ?customer b:region ?region ; b:segment <{NS}segment/{segment}> .
                  FILTER(?region = {region_term})
                }}"
            );
            let expected: Vec<_> = (0..RECORDS)
                .filter(|i| i % 8 == region && i % 5 == segment)
                .map(|i| {
                    [
                        format!("<{NS}order/{i:09}>"),
                        format!("<{NS}customer/{i:09}>"),
                        region_term.clone(),
                    ]
                })
                .collect();
            let start = Instant::now();
            let task = governed::query(&engine, &query, ontokiln_pack::v4::View::Asserted)?;
            let prepare_ns = start.elapsed().as_nanos();
            writeln!(
                out,
                "{}",
                json!({"case":case,"prepare_ns":prepare_ns,"query":query})
            )?;
            let compact = expected.len() as u64 * 3 * 4;
            for bytes in [compact, WIDE] {
                if let Err(error) = observe(out, &mut outcomes, &case, &task, bytes, |answer| {
                    check_orders(answer, &expected)
                }) {
                    let Some(rejected) = error.downcast_ref::<governed::Rejected>() else {
                        return Err(error);
                    };
                    ensure!(rejected.reason == Stop::AdmissionBytes, error);
                    missing += 1;
                    writeln!(
                        out,
                        "{}",
                        json!({"case":case,"bytes":bytes,"reference_rejection":rejected})
                    )?;
                }
            }
        }
    }
    let quote_stops = outcomes.quote_stops;
    summarize(out, outcomes)?;
    ensure!(
        missing == 0,
        "{missing} orders reference executions could not start"
    );
    ensure!(
        quote_stops == 0,
        "{quote_stops} order queries stopped at their quoted work limits"
    );
    Ok(())
}

fn observe(
    out: &mut impl Write,
    outcomes: &mut Outcomes,
    case: &str,
    task: &Prepared<'_>,
    bytes: u64,
    check: impl Fn(&Answer<'_, '_>) -> Result<()>,
) -> Result<()> {
    let pool = Governor::new(bytes);
    let ample = Limits {
        bytes,
        work: u64::MAX,
    };
    let reference = task
        .execute(&pool, ample)
        .with_context(|| format!("{case} reference, {bytes} bytes"))?;
    check(&reference)?;
    let usage = reference.usage();
    let reference_count = reference.count();
    let forecast = task.estimate();
    let quote = match reference.retried_from().unwrap_or(reference.choice()) {
        governed::Choice::Bind => &forecast.bind,
        governed::Choice::Hash => forecast.hash.as_ref().unwrap(),
        governed::Choice::Ordered => forecast.ordered.as_ref().unwrap(),
        governed::Choice::Hybrid(i) => &forecast.hybrid[usize::from(i)],
    };
    let quoted_work = quote.work;
    let reference_choice = reference.choice();
    let reference_initial = reference.retried_from().unwrap_or(reference_choice);
    let recursive = forecast.recursive;
    drop(reference);
    ensure!(pool.live_bytes() == 0 && usage.work > 1);
    let trials = [
        ("half", usage.work / 2),
        ("one_below", usage.work - 1),
        ("equal", usage.work),
        ("headroom", usage.work + usage.work.div_ceil(4)),
        ("forecast", quoted_work),
    ];
    for (boundary, work) in trials {
        let limits = Limits { bytes, work };
        let envelope = task.envelope(limits);
        let initial = envelope.as_ref().ok().map(|e| e.choice);
        let (status, observed, selected) = match task.execute(&pool, limits) {
            Ok(answer) => {
                check(&answer)?;
                ensure!(Some(answer.retried_from().unwrap_or(answer.choice())) == initial);
                ("complete", answer.usage(), Some(answer.choice()))
            }
            Err(error) => {
                ensure!(matches!(
                    error.reason,
                    Stop::AdmissionWork | Stop::AdmissionBytes | Stop::Work | Stop::Bytes
                ));
                ensure!(error.retried_from.or(error.plan) == initial);
                let status = match error.reason {
                    Stop::AdmissionWork => "admission_work",
                    Stop::AdmissionBytes => "admission_bytes",
                    Stop::Work => "work",
                    Stop::Bytes => "bytes",
                    _ => unreachable!(),
                };
                (status, error.usage, error.plan)
            }
        };
        let actual = observed.work;
        ensure!(actual <= work && observed.peak_bytes <= bytes && pool.live_bytes() == 0);
        if let Ok(envelope) = envelope {
            ensure!(envelope.work_upper.is_none_or(|upper| actual <= upper));
        }
        // The ample trial is a witness only when both limits cover its observed run.
        let reference_feasible = work >= usage.work;
        let witnessed_admission_rejection = status.starts_with("admission_") && reference_feasible;
        outcomes.reference_feasible += usize::from(reference_feasible);
        outcomes.complete_with_reference += usize::from(reference_feasible && status == "complete");
        outcomes.witnessed_rejections += usize::from(witnessed_admission_rejection);
        outcomes.quote_stops += usize::from(boundary == "forecast" && status != "complete");
        match status {
            "complete" => outcomes.complete += 1,
            "admission_work" => outcomes.admission_work += 1,
            "admission_bytes" => outcomes.admission_bytes += 1,
            "work" => outcomes.stopped_work.push(actual),
            "bytes" => outcomes.stopped_bytes.push(actual),
            _ => unreachable!(),
        }
        writeln!(
            out,
            "{}",
            json!({
                "case":case,"boundary":boundary,"bytes":bytes,"work_cap":work,
            "status":status,"work":actual,"peak_bytes":observed.peak_bytes,
                "rounds":observed.rounds,"intervals":observed.intervals,
                "physical_rows":observed.physical_rows,"delta_visits":observed.delta_visits,
                "initial":initial,"selected":selected,
                "reference_work":usage.work,"reference_peak_bytes":usage.peak_bytes,
                "reference_rounds":usage.rounds,"reference_intervals":usage.intervals,
                "reference_physical_rows":usage.physical_rows,"reference_delta_visits":usage.delta_visits,
                "reference_initial":reference_initial,
            "reference_selected":reference_choice,"reference_count":reference_count,
            "forecast_work":quoted_work,"forecast_bytes":quote.estimated_bytes,
            "forecast_rows":quote.estimated_rows,"forecast_scope":if recursive {"first_round"} else {"query"},
            "reference_feasible":reference_feasible,
                "witnessed_admission_rejection":witnessed_admission_rejection,
            })
        )?;
    }
    Ok(())
}

fn deep_chain(out: &mut impl Write, engine: &OntologyEngine, order: NodeOrder) -> Result<()> {
    let width = order.width();
    let node_at = |i| node(order.label(i), width);
    let root = node_at(0);
    let reach = "<urn:estimate:reach>";
    let edge = "<urn:estimate:deep>";
    let rules: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"seed","head":[root,reach,"?v"],"body":[[root,edge,"?v"]]},
        {"rule_id":"walk","head":[root,reach,"?v"],"body":[[root,reach,"?u"],["?u",edge,"?v"]]}
    ]))?;
    let start = Instant::now();
    let task = governed::rules(engine, Closure, &rules)?;
    let prepare_ms = start.elapsed().as_secs_f64() * 1_000.0;
    // One 4-byte bucket and one five-word slot for each inferred fact.
    let bytes = 4 + 20 * DEEP as u64;
    let pool = Governor::new(bytes);
    let wide = Limits {
        bytes,
        work: u64::MAX,
    };
    let envelope = task.envelope(wide).expect("recursive envelope");
    ensure!(
        envelope.work_upper.is_some_and(|upper| upper < 9_000_000),
        "conservative deep-chain bound: {:?}",
        envelope.work_upper
    );
    let start = Instant::now();
    let result = task.execute(&pool, wide)?;
    let execute_ms = start.elapsed().as_secs_f64() * 1_000.0;
    check_chain(&result, DEEP, None, reach, node_at)?;
    let usage = result.usage();
    ensure!(usage.peak_bytes == bytes && usage.rounds == DEEP as u64 + 1);
    ensure!(envelope.work_upper.is_none_or(|upper| usage.work <= upper));
    drop(result);
    ensure!(pool.live_bytes() == 0);

    let exact = Limits {
        bytes,
        work: usage.work,
    };
    check_chain(&task.execute(&pool, exact)?, DEEP, None, reach, node_at)?;
    for (limits, reason) in [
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
                ..exact
            },
            Stop::Bytes,
        ),
    ] {
        let error = task
            .execute(&pool, limits)
            .err()
            .context("expected rejection")?;
        ensure!(error.reason == reason && pool.live_bytes() == 0);
    }
    writeln!(
        out,
        "{}",
        json!({
            "case": "recursive_deep", "node_width": width, "first_round_work": task.estimate().bind.work,
            "envelope": envelope, "usage": usage, "prepare_ms": prepare_ms, "execute_ms": execute_ms,
        })
    )?;
    out.flush()?;
    Ok(())
}

fn main() -> Result<()> {
    let args = Args::parse();
    let mut out = io::BufWriter::new(io::stdout().lock());
    if let Some(path) = &args.orders_pack {
        return order_join_matrix(&mut out, path);
    }
    let mut outcomes = Outcomes::default();
    let dir = tempfile::tempdir()?;
    let graph = if args.correlation_skew {
        correlation_data()
    } else if args.wide_head {
        wide_head_data()
    } else {
        dataset(args.deep)
    };
    let digest = format!("{:x}", Sha256::digest(graph.as_bytes()));
    let path = dir.path().join(if args.wide_head {
        "fixed.trig"
    } else {
        "fixed.ttl"
    });
    fs::write(&path, &graph)?;
    let (engine, stats) = OntologyEngine::build(
        &[Source {
            path,
            document_id: "estimator-v1".into(),
            format: if args.wide_head { "trig" } else { "turtle" }.into(),
            base_iri: None,
            expected_sha256: digest.clone(),
        }],
        "no-rules-v1",
        &[],
    )?;
    writeln!(
        out,
        "{}",
        json!({"suite":"v4-estimate-quality/v1","source_sha256":digest,
        "explicit_facts":stats.explicit_facts,"kernel":ontokiln::identity::kernel()})
    )?;
    if args.wide_head {
        return wide_head(&mut out, &engine);
    }
    if args.correlation_skew {
        return correlation_skew(&mut out, &engine);
    }
    if let Some(order) = args.deep {
        return deep_chain(&mut out, &engine, order);
    }
    let grouped = governed::query(
        &engine,
        &format!("{PREFIX} SELECT ?r WHERE {{ ?r :key ?k . ?k :leaf ?a . ?k :leaf ?b }}"),
        Closure,
    )?;
    for bytes in [128 * 12, WIDE] {
        observe(
            &mut out,
            &mut outcomes,
            "skewed_projection",
            &grouped,
            bytes,
            check_roots,
        )?;
    }
    let count = governed::query(
        &engine,
        &format!(
            "{PREFIX} SELECT (COUNT(*) AS ?n) WHERE {{
        ?r :key ?k . ?k :leaf ?v . ?r :direct ?v
    }}"
        ),
        Closure,
    )?;
    // For each key, (key + i/8) mod 16 visits each leaf exactly once.
    let expected = (0..8).map(degree).sum::<usize>() as u64;
    for bytes in [0, WIDE] {
        observe(
            &mut out,
            &mut outcomes,
            "correlated_three_way",
            &count,
            bytes,
            |a| check_count(a, expected),
        )?;
    }
    // The complete short prefix makes this frozen binding quote exact.
    let exact = Limits {
        bytes: 0,
        work: 6004,
    };
    let pool = Governor::new(0);
    ensure!(count.estimate().bind.work == exact.work);
    check_count(&count.execute(&pool, exact)?, expected)?;
    let below = count
        .execute(
            &pool,
            Limits {
                work: exact.work - 1,
                ..exact
            },
        )
        .err()
        .context("one fewer work unit cannot finish the binding plan")?;
    ensure!(below.reason == Stop::AdmissionWork && below.usage.work == 0);
    // Keep the same Pack. Only the discovery order of the rule heads changes.
    for (case, values) in [
        ("reverse", (1..=128).rev().collect::<Vec<_>>()),
        ("interleaved", (1..=64).flat_map(|i| [i, 129 - i]).collect()),
    ] {
        let program: Vec<Rule> = values
            .iter()
            .enumerate()
            .map(|(i, &v)| {
                serde_json::from_value(json!({
                    "rule_id":format!("record{i:03}"),
                    "head":[name("n", 0), "<urn:estimate:record>", name("n", v)],
                    "body":[[name("n", i), "<urn:estimate:long>", name("n", i+1)]],
                }))
            })
            .collect::<serde_json::Result<_>>()?;
        let task = governed::rules(&engine, Closure, &program)?;
        let pool = Governor::new(WIDE);
        let answer = task.execute(
            &pool,
            Limits {
                bytes: WIDE,
                work: u64::MAX,
            },
        )?;
        ensure!(answer.count() == values.len() as u64);
        for ([g, s, p, o], v) in answer.facts().zip(values) {
            let term = |id| answer.prepared().term(id);
            ensure!(
                g == DEFAULT_GRAPH
                    && term(s) == Some("<urn:estimate:n000>")
                    && term(p) == Some("<urn:estimate:record>")
                    && term(o) == Some(name("n", v).as_str())
            );
        }
        writeln!(
            out,
            "{}",
            json!({
                "rule_head_order": case,
                "facts": answer.count(),
                "usage": answer.usage(),
            })
        )?;
    }
    let optional = governed::query(
        &engine,
        &format!(
            "{PREFIX} SELECT (COUNT(*) AS ?n) WHERE {{
        ?r :key ?k OPTIONAL {{ ?k :leaf ?v }} FILTER(!BOUND(?v))
    }}"
        ),
        Closure,
    )?;
    for bytes in [0, WIDE] {
        observe(
            &mut out,
            &mut outcomes,
            "optional_miss",
            &optional,
            bytes,
            |a| check_count(a, 16),
        )?;
    }
    for (length, relation) in [(12, "short"), (48, "medium"), (128, "long")] {
        let relation_iri = format!("<urn:estimate:{relation}>");
        let program: Vec<Rule> = serde_json::from_value::<Vec<Rule>>(json!([
            {"rule_id":"seed","head":["<urn:estimate:n000>","<urn:estimate:reach>","?v"],
             "body":[["<urn:estimate:n000>",relation_iri,"?v"]]},
            {"rule_id":"walk","head":["<urn:estimate:n000>","<urn:estimate:reach>","?v"],
             "body":[["<urn:estimate:n000>","<urn:estimate:reach>","?u"],["?u",relation_iri,"?v"]]}
        ]))?;
        let task = governed::rules(&engine, Closure, &program)?;
        observe(
            &mut out,
            &mut outcomes,
            &format!("recursive_{relation}"),
            &task,
            WIDE,
            |a| check_chain(a, length, None, "<urn:estimate:reach>", |i| node(i, 3)),
        )?;
    }
    // The asserted chain and the output reuse one predicate. Only the
    // named atom can consume derived rows.
    let graph = "<urn:estimate:derived>";
    let pred = "<urn:estimate:long>";
    let program: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"seed","head":[graph,"<urn:estimate:n000>",pred,"?v"],
         "body":[["<urn:estimate:n000>",pred,"?v"]]},
        {"rule_id":"walk","head":[graph,"<urn:estimate:n000>",pred,"?v"],
         "body":[[graph,"<urn:estimate:n000>",pred,"?u"],["?u",pred,"?v"]]}
    ]))?;
    let task = governed::rules(&engine, Closure, &program)?;
    let pool = Governor::new(WIDE);
    let result = task.execute(
        &pool,
        Limits {
            bytes: WIDE,
            work: u64::MAX,
        },
    )?;
    check_chain(&result, 128, Some(graph), pred, |i| node(i, 3))?;
    let usage = result.usage();
    drop(result);
    let exact = Limits {
        bytes: usage.peak_bytes,
        work: usage.work,
    };
    check_chain(&task.execute(&pool, exact)?, 128, Some(graph), pred, |i| {
        node(i, 3)
    })?;
    let short = task
        .execute(
            &pool,
            Limits {
                work: exact.work - 1,
                ..exact
            },
        )
        .err()
        .context("expected a work rejection")?;
    ensure!(short.reason == Stop::Work && pool.live_bytes() == 0);
    let short = task
        .execute(
            &pool,
            Limits {
                bytes: exact.bytes - 1,
                ..exact
            },
        )
        .err()
        .context("expected a byte rejection")?;
    ensure!(short.reason == Stop::Bytes && pool.live_bytes() == 0);
    writeln!(out, "{}", json!({"case":"named_frontier", "usage":usage}))?;
    let carry = "<urn:estimate:carry>";
    let program: Vec<Rule> = serde_json::from_value(json!([
        {"rule_id":"move","head":[carry,"?x",pred,"?y"],
         "body":[["?x",pred,"?y"]]},
        {"rule_id":"side","head":[graph,"?x",pred,"?y"],
         "body":[[carry,"?x",pred,"?y"]]},
        {"rule_id":"wrong_graph","head":[graph,"?x",pred,"?y"],
         "body":[["<urn:estimate:unreachable>","?x",pred,"?y"]]}
    ]))?;
    let copied = governed::rules(&engine, Closure, &program)?;
    let answer = copied.execute(
        &pool,
        Limits {
            bytes: WIDE,
            work: u64::MAX,
        },
    )?;
    ensure!(answer.count() == 256 && answer.facts().count() == 256);
    // The Pack predicate interval is POS (object, then subject).
    for (i, [g, s, p, o]) in answer.facts().enumerate() {
        let term = |id| answer.prepared().term(id);
        ensure!(
            term(g) == Some(if i < 128 { carry } else { graph })
                && term(s) == Some(name("n", i % 128).as_str())
                && term(p) == Some(pred)
                && term(o) == Some(name("n", i % 128 + 1).as_str())
        );
    }
    writeln!(
        out,
        "{}",
        json!({"case":"disjoint_frontiers", "usage":answer.usage()})
    )?;
    summarize(&mut out, outcomes)
}

fn summarize(out: &mut impl Write, outcomes: Outcomes) -> Result<()> {
    let trials = outcomes.complete
        + outcomes.admission_work
        + outcomes.admission_bytes
        + outcomes.stopped_work.len()
        + outcomes.stopped_bytes.len();
    writeln!(
        out,
        "{}",
        json!({"summary":{
            "trials":trials,"complete":outcomes.complete,
            "admission_work":outcomes.admission_work,"admission_bytes":outcomes.admission_bytes,
        "reference_feasible":outcomes.reference_feasible,
        "complete_with_reference":outcomes.complete_with_reference,
            "witnessed_admission_rejections":outcomes.witnessed_rejections,
            "stopped_work_charges":outcomes.stopped_work,"stopped_bytes_charges":outcomes.stopped_bytes
        }})
    )?;
    out.flush()?;
    ensure!(
        outcomes.complete_with_reference == outcomes.reference_feasible,
        "a budget with a complete reference did not finish"
    );
    Ok(())
}
