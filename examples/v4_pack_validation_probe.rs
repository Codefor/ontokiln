//! Measure secondary index construction and final validation independently.
//! Start the optional deadline at the check before the requested phase.
//! Save successful Packs outside the measured intervals.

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
    /// Apply the deadline before laying out the secondary indexes.
    #[arg(long)]
    index: bool,
    /// Use a high-cardinality relation to exercise sparse construction.
    #[arg(long)]
    sparse: bool,
    /// Spread the predicates across the sparse dictionary as well.
    #[arg(long, requires = "sparse")]
    wide_predicates: bool,
    /// Override the number of index polls when testing an older implementation.
    #[arg(long)]
    index_polls: Option<usize>,
}

#[derive(Debug)]
struct Stopped;
impl std::fmt::Display for Stopped {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        out.write_str("Pack construction deadline")
    }
}
impl std::error::Error for Stopped {}

fn main() -> Result<()> {
    let a = Args::parse();
    ensure!((1..=5_000_000).contains(&a.rows));
    let term_count = if a.sparse {
        a.rows.div_ceil(8) + 16
    } else {
        a.rows.div_ceil(1000).max(1000)
    };
    let width = if a.sparse { 7 } else { 4 };
    let terms = (0..term_count)
        .map(|id| format!("<urn:v{id:0width$}>"))
        .collect();
    // This generator's first object is zero, so OR tracks varying bytes.
    let sparse_bounds = Cell::new((0usize, 0usize));
    let predicate_bounds = Cell::new((0usize, 0usize));
    let rows = (0..a.rows).map(|n| {
        let [s, p, o] = if a.sparse {
            let spread = (n as u64).wrapping_mul(0x9e3779b97f4a7c15) >> 17;
            let object = (spread % term_count as u64) as usize;
            let predicate = if a.wide_predicates {
                let group = (n / 8) as u64;
                let spread = group.wrapping_mul(0xd6e8_feb8_6659_fd93) >> 19;
                (spread % (term_count - 7) as u64) as usize + n % 8
            } else {
                n % 8
            };
            if a.index_polls.is_none() {
                let (max, variation) = sparse_bounds.get();
                sparse_bounds.set((max.max(object), variation | object));
                if a.wide_predicates {
                    let (max, variation) = predicate_bounds.get();
                    predicate_bounds.set((max.max(predicate), variation | predicate));
                }
            }
            [n / 8, predicate, object]
        } else {
            [n / 1000, 0, n % 1000]
        };
        Statement {
            quad: [DEFAULT_GRAPH, s as u32, p as u32, o as u32],
            asserted: true,
            sources: vec![0],
        }
    });
    let mut metadata = Metadata::new("no-rules-v1", true);
    metadata.documents.push(Document {
        document_id: "validation.nt".into(),
        sha256: "0".repeat(64),
        format: "ntriples".into(),
        base_iri: None,
    });
    let index_start = Cell::new(None::<Instant>);
    let validation_start = Cell::new(None::<Instant>);
    let polls = Cell::new(0);
    let before_index = a.rows.div_ceil(256) + 3;
    let after_index = Cell::new(None);
    let deadline = a.deadline_ms.map(Duration::from_millis);
    let check = || -> Result<()> {
        let next = polls.get() + 1;
        polls.set(next);
        if next == before_index {
            let windows = a.rows.div_ceil(4096);
            let index_polls = a.index_polls.unwrap_or_else(|| {
                if term_count <= a.rows / 8 {
                    1 + 4 * windows + 3 * term_count.div_ceil(4096)
                } else if a.rows < 4096 {
                    2
                } else {
                    let passes = |(distance, variation): (usize, usize), spare: bool| {
                        if distance == 0 {
                            windows
                        } else if distance < 256 {
                            2 * windows + 1
                        } else if distance < a.rows / 4 {
                            2 * windows + 2 * (distance + 1).div_ceil(4096) + usize::from(!spare)
                        } else {
                            let bytes = (variation as u32)
                                .to_le_bytes()
                                .into_iter()
                                .filter(|&byte| byte != 0)
                                .count();
                            bytes * (2 * windows + 1)
                                + usize::from(!spare && bytes > 1) * (1 + windows)
                        }
                    };
                    let predicate = if a.wide_predicates {
                        predicate_bounds.get()
                    } else {
                        (7, 7)
                    };
                    // Two field scans and the checks between and after orders.
                    2 * windows + passes(sparse_bounds.get(), true) + passes(predicate, false) + 2
                }
            });
            after_index.set(Some(next + index_polls));
            index_start.set(Some(Instant::now()));
        }
        if after_index.get() == Some(next) {
            validation_start.set(Some(Instant::now()));
        }
        if a.index && after_index.get().is_some_and(|end| next > end) {
            return Ok(());
        }
        let phase_start = if a.index {
            index_start.get()
        } else {
            validation_start.get()
        };
        if let (Some(start), Some(limit)) = (phase_start, deadline)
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
    let returned = Instant::now();
    let elapsed = returned.duration_since(start);
    let before = index_start
        .get()
        .context("secondary index phase was not reached")?;
    let validated = validation_start.get();
    ensure!(
        a.index || validated.is_some(),
        "final validator was not reached"
    );
    let index_end = if a.index && pack.is_err() {
        returned
    } else {
        validated.unwrap_or(returned)
    };
    let index_ms = index_end.duration_since(before).as_secs_f64() * 1000.;
    let final_ms = validated.map(|at| returned.duration_since(at).as_secs_f64() * 1000.);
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
                        "elapsed_ms":elapsed.as_secs_f64()*1000.,"index_ms":index_ms,"final_ms":final_ms})
    );
    if let Some(path) = a.pack {
        built
            .context("--pack requires a complete build")?
            .save(&path)?;
    }
    Ok(())
}
