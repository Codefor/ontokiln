//! Measure cold and warm validation with Shapes embedded in a resident Pack.
#[path = "support/allocations.rs"]
mod allocations;

use allocations::{LIVE, PEAK};
use anyhow::{Result, ensure};
use clap::{Parser, ValueEnum};
use ontokiln::engine::{
    OntologyEngine,
    controlled::{Options, Response, Status, validate},
};
use ontokiln_pack::v4::{DEFAULT_GRAPH, Metadata, PackV4, Statement};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    path::PathBuf,
    sync::{Barrier, atomic::Ordering::Relaxed},
    thread,
    time::{Duration, Instant},
};

const FACTS: u32 = 262_144;
const SH: &str = "http://www.w3.org/ns/shacl#";
const RDF: &str = "http://www.w3.org/1999/02/22-rdf-syntax-ns#";
const STEM: &str = "<urn:embedded:s000000>";
const PREDICATE: &str = "<urn:embedded:p>";
const OBJECT: &str = "<urn:embedded:o>";
const EXTRA_VALUES: [&str; 5] = [
    r#""07"^^<http://www.w3.org/2001/XMLSchema#integer>"#,
    r#""7"^^<http://www.w3.org/2001/XMLSchema#integer>"#,
    r#""11.1"^^<http://www.w3.org/2001/XMLSchema#decimal>"#,
    r#""une,\" phrase"@en"#,
    "_:z_v",
];
const SHAPE: &str = "<urn:embedded:shape>";
const PROPERTY: &str = "<urn:embedded:property>";
const GRAPH: &str = "<urn:embedded:named>";
const WINDOW: Duration = Duration::from_millis(5);

#[derive(Clone, Copy, PartialEq, Eq, ValueEnum)]
enum Lexical {
    Pattern,
    MinLength,
    LanguageIn,
}

#[derive(Parser)]
struct Args {
    pack: PathBuf,
    #[arg(long)]
    build: bool,
    #[arg(long, conflicts_with = "build")]
    cancel: bool,
    #[arg(long, conflicts_with_all = ["build", "cancel"])]
    complete: bool,
    #[arg(long, default_value_t = 1, value_parser = clap::value_parser!(u32).range(1..=i64::from(FACTS)))]
    targets: u32,
    #[arg(long)]
    with_class: bool,
    #[arg(long, requires = "with_class", conflicts_with = "named_duplicates")]
    mixed_values: bool,
    #[arg(long, conflicts_with_all = ["mixed_values", "named_duplicates"])]
    wide_values: bool,
    #[arg(
        long,
        value_enum,
        requires = "wide_values",
        conflicts_with = "with_class"
    )]
    lexical: Option<Lexical>,
    #[arg(long, value_parser = clap::value_parser!(u32).range(1..=256))]
    language_ranges: Option<u32>,
    #[arg(long, requires = "build")]
    named_duplicates: bool,
}

fn extra_values(args: &Args) -> Vec<String> {
    if args.lexical == Some(Lexical::LanguageIn) {
        (0..4095).map(|i| format!(r#""{i:04}"@en-us"#)).collect()
    } else if args.wide_values {
        (0..4095)
            .map(|i| format!(r#""{i:04}"^^<http://www.w3.org/2001/XMLSchema#integer>"#))
            .collect()
    } else if args.mixed_values {
        EXTRA_VALUES.iter().map(|term| (*term).to_owned()).collect()
    } else {
        Vec::new()
    }
}

fn build(args: &Args) -> Result<()> {
    ensure!(!args.named_duplicates || args.targets == 1);
    let extra_values = extra_values(args);
    let mut shapes = vec![
        [SHAPE.into(), format!("<{SH}targetNode>"), STEM.into()],
        [SHAPE.into(), format!("<{SH}property>"), PROPERTY.into()],
        [PROPERTY.into(), format!("<{SH}path>"), PREDICATE.into()],
        [
            PROPERTY.into(),
            format!("<{SH}minCount>"),
            format!(
                "\"{}\"^^<http://www.w3.org/2001/XMLSchema#integer>",
                if args.with_class || args.lexical.is_some() {
                    1
                } else {
                    2
                }
            ),
        ],
    ];
    let subjects: Vec<_> = (0..FACTS)
        .map(|i| format!("<urn:embedded:s{i:06}>"))
        .collect();
    shapes.extend(
        subjects[1..args.targets as usize]
            .iter()
            .map(|subject| [SHAPE.into(), format!("<{SH}targetNode>"), subject.clone()]),
    );
    if args.with_class {
        shapes.push([
            PROPERTY.into(),
            format!("<{SH}class>"),
            "<urn:embedded:missing-class>".into(),
        ]);
    }
    if let Some(lexical) = args.lexical {
        let (name, term) = match lexical {
            Lexical::Pattern => ("pattern", r#""^Z""#),
            Lexical::MinLength => (
                "minLength",
                r#""99"^^<http://www.w3.org/2001/XMLSchema#integer>"#,
            ),
            Lexical::LanguageIn => {
                let count = args.language_ranges.unwrap_or(256);
                for i in 0..count {
                    let node = format!("_:language{i:03}");
                    let (term, rest) = if i + 1 == count {
                        (r#""enx""#.into(), format!("<{RDF}nil>"))
                    } else {
                        (
                            format!(r#""qaa-x-{i:03}""#),
                            format!("_:language{:03}", i + 1),
                        )
                    };
                    shapes.push([node.clone(), format!("<{RDF}first>"), term]);
                    shapes.push([node, format!("<{RDF}rest>"), rest]);
                }
                ("languageIn", "_:language000")
            }
        };
        shapes.push([PROPERTY.into(), format!("<{SH}{name}>"), term.into()]);
    }
    let mut terms = subjects.clone();
    terms.extend([GRAPH.into(), OBJECT.into(), PREDICATE.into()]);
    terms.extend(shapes.iter().flatten().cloned());
    terms.extend(extra_values.iter().cloned());
    terms.sort_unstable();
    terms.dedup();
    let index = |word: &str| {
        terms
            .binary_search_by(|term| term.as_str().cmp(word))
            .unwrap() as u32
    };
    let id_p = index(PREDICATE);
    let id_o = index(OBJECT);
    let mut rows: Vec<_> = subjects
        .iter()
        .map(|subject| Statement {
            quad: if args.named_duplicates {
                [index(subject), index(STEM), id_p, id_o]
            } else {
                [DEFAULT_GRAPH, index(subject), id_p, id_o]
            },
            asserted: true,
            sources: vec![],
        })
        .collect();
    for subject in &subjects[..args.targets as usize] {
        for term in &extra_values {
            rows.push(Statement {
                quad: [DEFAULT_GRAPH, index(subject), id_p, index(term)],
                asserted: true,
                sources: vec![],
            });
        }
    }
    rows.push(Statement {
        quad: [index(GRAPH), index(STEM), id_p, id_o],
        asserted: false,
        sources: vec![],
    });
    rows.extend(shapes.iter().map(|[s, p, o]| Statement {
        quad: [DEFAULT_GRAPH, index(s), index(p), index(o)],
        asserted: true,
        sources: vec![],
    }));
    PackV4::from_statements(terms, rows, Metadata::new("no-rules-v1", true))?.save(&args.pack)
}

fn run(engine: &OntologyEngine, options: &Options) -> Response {
    validate(engine, None, None, None, 64, options)
}

fn verify(reply: &Response, args: &Args) -> Result<String> {
    ensure!(reply.report.status == Status::Complete, "{reply:?}");
    let mut value: Value = serde_json::from_slice(reply.answer.as_ref().unwrap())?;
    let extra_values = extra_values(args);
    let value_count = 1 + extra_values.len();
    ensure!(
        value["conforms"] == false && value["violations"] == args.targets as usize * value_count
    );
    ensure!(value["report"]["target_count"] == args.targets);
    let component = match args.lexical {
        Some(Lexical::Pattern) => "Pattern",
        Some(Lexical::MinLength) => "MinLength",
        Some(Lexical::LanguageIn) => "LanguageIn",
        None if args.with_class => "Class",
        None => "MinCount",
    };
    let component = format!("{SH}{component}ConstraintComponent");
    let rows = value["report"]["violations"].as_array().unwrap();
    let mut observed = BTreeSet::new();
    for row in rows {
        ensure!(row["source_constraint_component"] == component);
        ensure!(row["source_shape"] == "urn:embedded:property");
        ensure!(row["path"] == PREDICATE);
        if args.lexical.is_some() {
            let term = row["value_term"].as_str().unwrap();
            let display = if term == OBJECT {
                "urn:embedded:o"
            } else {
                term.strip_prefix('"').unwrap().split_once('"').unwrap().0
            };
            ensure!(row["value"] == display);
        }
        ensure!(observed.insert((
            row["focus_term"].as_str().unwrap(),
            row["value_term"].as_str(),
        )));
    }
    ensure!(observed.len() == args.targets as usize * value_count);
    for i in 0..args.targets {
        let focus = format!("<urn:embedded:s{i:06}>");
        let expected = (args.with_class || args.lexical.is_some()).then_some(OBJECT);
        ensure!(observed.contains(&(focus.as_str(), expected)));
        for term in &extra_values {
            ensure!(
                observed.contains(&(focus.as_str(), Some(term.as_str()))),
                "missing {focus} {term}"
            );
        }
    }
    let kernel = value["report"]["kernel"].as_object_mut().unwrap();
    kernel.remove("source_revision");
    kernel.remove("kernel_sha256");
    Ok(format!("{:x}", Sha256::digest(serde_json::to_vec(&value)?)))
}

fn main() -> Result<()> {
    let args = Args::parse();
    let uses_language = args.lexical == Some(Lexical::LanguageIn);
    ensure!(
        args.language_ranges.is_none() || uses_language,
        "--language-ranges requires --lexical language-in"
    );
    ensure!(
        !args.wide_values || (args.targets == 1 && (args.with_class || args.lexical.is_some())),
        "wide values require one target and a Class or lexical constraint"
    );
    if args.build {
        return build(&args);
    }
    ensure!(!cfg!(debug_assertions), "use Release for timing");
    let engine = OntologyEngine::load_pack(&args.pack)?;
    let language_list_rows = if uses_language {
        2 * args.language_ranges.unwrap_or(256) as usize
    } else {
        0
    };
    ensure!(
        engine.pack().quad_count()
            == (FACTS + args.targets + 4) as usize
                + usize::from(args.with_class || args.lexical.is_some())
                + language_list_rows
                + args.targets as usize * extra_values(&args).len()
    );
    let before = LIVE.load(Relaxed);
    PEAK.store(before, Relaxed);
    if args.complete {
        let (first, stages) = ontokiln::shacl::measure(|| run(&engine, &Options::default()));
        let peak = PEAK.load(Relaxed).saturating_sub(before);
        let digest = verify(&first, &args)?;
        let hot = run(&engine, &Options::default());
        ensure!(verify(&hot, &args)? == digest);
        println!(
            "{}",
            json!({
                "kernel": ontokiln::identity::kernel(),
                "cold_complete_ms": first.report.elapsed_ms,
                "cold_peak_bytes_above_start": peak,
                "hot_ms": hot.report.elapsed_ms,
                "stages": stages,
                "report_sha256":digest,
            })
        );
        return Ok(());
    }
    let (stopped, after_signal_ms) = if args.cancel {
        let options = Options::default();
        let barrier = Barrier::new(2);
        thread::scope(|threads| {
            let signal = threads.spawn(|| {
                barrier.wait();
                thread::sleep(WINDOW);
                let moment = Instant::now();
                options.cancellation.cancel();
                moment
            });
            barrier.wait();
            let stopped = run(&engine, &options);
            let end = Instant::now();
            let sent = signal.join().unwrap();
            (
                stopped,
                Some(end.saturating_duration_since(sent).as_secs_f64() * 1000.),
            )
        })
    } else {
        (
            run(
                &engine,
                &Options {
                    timeout: Some(WINDOW),
                    ..Options::default()
                },
            ),
            None,
        )
    };
    let expect = if args.cancel {
        Status::Cancelled
    } else {
        Status::TimedOut
    };
    ensure!(
        stopped.report.status == expect && stopped.answer.is_none(),
        "{stopped:?}"
    );
    let stopped_heap = PEAK.load(Relaxed).saturating_sub(before);
    let retained_heap = LIVE.load(Relaxed).saturating_sub(before);
    let retry = run(&engine, &Options::default());
    let digest = verify(&retry, &args)?;
    let hot = run(&engine, &Options::default());
    ensure!(verify(&hot, &args)? == digest);
    println!(
        "{}",
        json!({
            "kernel": ontokiln::identity::kernel(),
            "stop": stopped.report.status,
            "cold_stop_ms":stopped.report.elapsed_ms,
            "signal_to_return_ms":after_signal_ms,
            "cold_peak_bytes_above_start":stopped_heap,
            "retained_bytes_above_start":retained_heap,
            "retry_ms":retry.report.elapsed_ms, "hot_ms":hot.report.elapsed_ms,
            "report_sha256":digest,
        })
    );
    Ok(())
}
