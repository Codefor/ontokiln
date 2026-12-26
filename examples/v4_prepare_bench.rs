//! Time source preparation alone, with optional verification outside the interval.
use anyhow::{Result, ensure};
use clap::Parser;
use ontokiln::engine::controlled::{self, Options, Status};
use ontokiln_compiler::v4::{Source, prepare_sources};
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
    /// Use the checked API even when no timeout is set.
    #[arg(long)]
    checked: bool,
    /// Deadline of the checked API, in milliseconds.
    #[arg(long, requires = "checked")]
    timeout_ms: Option<u64>,
    /// Save a Pack after a successful preparation, outside the timed interval.
    #[arg(long)]
    verify_pack: Option<PathBuf>,
}

fn main() -> Result<()> {
    let args = Args::parse();
    let sources: Vec<Source> = serde_json::from_slice(&fs::read(&args.sources)?)?;
    let start = Instant::now();
    let (prepared, status) = if args.checked {
        let outcome = controlled::prepare_sources(
            &sources,
            &Options {
                timeout: args.timeout_ms.map(Duration::from_millis),
                ..Options::default()
            },
        );
        ensure!(outcome.error.is_none(), "{:?}", outcome.error);
        (outcome.prepared, outcome.status)
    } else {
        (Some(prepare_sources(&sources)?), Status::Complete)
    };
    let elapsed_ms = start.elapsed().as_secs_f64() * 1000.;
    ensure!(prepared.is_some() == (status == Status::Complete));
    println!(
        "{}",
        json!({
            "elapsed_ms": elapsed_ms, "status": status, "documents": sources.len()
        })
    );
    if let Some(path) = args.verify_pack {
        prepared
            .expect("verification needs complete sources")
            .compile(&[])?
            .save(&path)?;
    }
    Ok(())
}
