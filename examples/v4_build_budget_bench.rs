//! Time a prepared build, leaving source parsing and Pack verification outside the interval.
use anyhow::{Result, ensure};
use clap::Parser;
use ontokiln::engine::{
    OntologyEngine,
    controlled::{self, Options, Status},
};
use ontokiln_compiler::v4::{Source, prepare_sources};
use ontokiln_compiler::v4_materialize::Rule;
use serde_json::json;
use std::{
    fs,
    path::PathBuf,
    time::{Duration, Instant},
};

#[derive(Parser)]
struct Args {
    /// JSON array of pinned Source values.
    sources: PathBuf,
    /// Rule profile passed to the SDK.
    profile: String,
    /// JSON rule array, when the workload defines custom rules.
    #[arg(long)]
    rules: Option<PathBuf>,
    /// Use the budgeted API with the same frozen sources.
    #[arg(long)]
    checked: bool,
    /// Deadline of the budgeted build, excluding preparation of the prefix.
    #[arg(long, requires = "checked")]
    timeout_ms: Option<u64>,
    /// Save the built Pack outside the measured interval.
    #[arg(long)]
    verify_pack: Option<PathBuf>,
}

fn main() -> Result<()> {
    let args = Args::parse();
    let sources: Vec<Source> = serde_json::from_slice(&fs::read(args.sources)?)?;
    let rules: Vec<Rule> = match args.rules {
        Some(path) => serde_json::from_slice(&fs::read(path)?)?,
        None => vec![],
    };
    let prepared = prepare_sources(&sources)?;
    let start = Instant::now();
    let (built, status) = if args.checked {
        let response = controlled::build_prepared(
            prepared,
            &[],
            &args.profile,
            &rules,
            &Options {
                timeout: args.timeout_ms.map(Duration::from_millis),
                ..Options::default()
            },
        );
        ensure!(response.error.is_none(), "{:?}", response.error);
        (response.built, response.status)
    } else {
        (
            Some(OntologyEngine::build_prepared(
                prepared,
                &[],
                &args.profile,
                &rules,
            )?),
            Status::Complete,
        )
    };
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.;
    ensure!(built.is_some() == (status == Status::Complete));
    let counts = built.as_ref().map(|(engine, stats)| {
        json!({
            "explicit": stats.explicit_facts, "inferred": stats.inferred_facts,
            "iterations": stats.fixpoint_iterations, "closure": engine.pack().quad_count()
        })
    });
    println!(
        "{}",
        json!({"elapsed_ms": elapsed_ms, "status": status, "counts": counts})
    );
    if let Some(path) = args.verify_pack {
        built
            .expect("verification needs a complete build")
            .0
            .save_pack(&path)?;
    }
    Ok(())
}
