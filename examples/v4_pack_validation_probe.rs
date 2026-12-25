//! Measure Pack construction and the final validation phase independently.
//! The optional deadline starts at the existing poll just before assembly.
//! Save successful Packs outside both measured intervals.

use anyhow::{Context, Result, ensure};
use clap::Parser;
use ontokiln_pack::v4::{DEFAULT_GRAPH, Document, Metadata, PackV4, Statement};
use serde_json::json;
use std::{
    cell::Cell,
    path::PathBuf,
    time::{Duration, Instant},
};

#[derive(Parser)]
struct Args {
    #[arg(long, default_value_t = 2_250_000)]
    rows: usize,
    #[arg(long)]
    deadline_ms: Option<u64>,
    #[arg(long)]
    pack: Option<PathBuf>,
}

#[derive(Debug)]
struct Stopped;
impl std::fmt::Display for Stopped {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str("deadline in final validation")
    }
}
impl std::error::Error for Stopped {}

fn main() -> Result<()> {
    let a = Args::parse();
    ensure!((1..=5_000_000).contains(&a.rows));
    let terms = (0..a.rows.div_ceil(1000).max(1000))
        .map(|id| format!("<urn:v{id:04}>"))
        .collect();
    let rows = (0..a.rows).map(|n| Statement {
        quad: [DEFAULT_GRAPH, (n / 1000) as u32, 0, (n % 1000) as u32],
        asserted: true,
        sources: vec![0],
    });
    let mut metadata = Metadata::new("no-rules-v1", true);
    metadata.documents.push(Document {
        document_id: "validation.nt".into(),
        sha256: "0".repeat(64),
        format: "ntriples".into(),
        base_iri: None,
    });
    let phase = Cell::new(None::<Instant>);
    let polls = Cell::new(0);
    let gate = a.rows.div_ceil(256) + 4;
    let deadline = a.deadline_ms.map(Duration::from_millis);
    let check = || -> Result<()> {
        let next = polls.get() + 1;
        polls.set(next);
        if next == gate {
            phase.set(Some(Instant::now()));
        }
        if let (Some(start), Some(limit)) = (phase.get(), deadline)
            && start.elapsed() >= limit
        {
            return Err(Stopped.into());
        }
        Ok(())
    };
    let start = Instant::now();
    let pack =
        PackV4::from_sorted_statements_checked(terms, rows, metadata, &check).and_then(|pack| {
            check()?;
            Ok(pack)
        });
    let elapsed = start.elapsed();
    let phase = phase
        .get()
        .context("final validator was not reached")?
        .elapsed();
    let (status, count, built) = match pack {
        Ok(pack) => {
            assert_eq!(pack.quad_count(), a.rows);
            ("complete", Some(a.rows), Some(pack))
        }
        Err(e) if e.is::<Stopped>() => ("timed_out", None, None),
        Err(e) => return Err(e),
    };
    println!(
        "{}",
        json!({"status":status,"rows":count,"polls":polls.get(),
                        "elapsed_ms":elapsed.as_secs_f64()*1000.,"final_ms":phase.as_secs_f64()*1000.})
    );
    if let Some(path) = a.pack {
        built
            .context("--pack requires a complete build")?
            .save(&path)?;
    }
    Ok(())
}
