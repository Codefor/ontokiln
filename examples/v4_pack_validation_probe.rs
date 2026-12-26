//! Measure SPO order, secondary index construction and final validation.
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
    /// Apply the deadline before the SPO permutation is initialized.
    #[arg(long, conflicts_with = "index")]
    primary: bool,
    /// Spread the same triples across ordered named graphs and the default graph.
    #[arg(long, default_value_t = 1)]
    graphs: usize,
    /// Override the number of SPO polls when testing an older implementation.
    #[arg(long)]
    primary_polls: Option<usize>,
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
    ensure!((1..=a.rows.min(10_000)).contains(&a.graphs));
    let term_count = (if a.sparse {
        a.rows.div_ceil(8) + 16
    } else {
        a.rows.div_ceil(1000).max(1000)
    })
    .max(a.graphs);
    let width = if a.sparse || term_count > 10_000 {
        7
    } else {
        4
    };
    let terms = (0..term_count)
        .map(|id| format!("<urn:v{id:0width$}>"))
        .collect();
    // This generator's first object is zero, so OR tracks varying bytes.
    let sparse_bounds = Cell::new((0usize, 0usize));
    let predicate_bounds = Cell::new((0usize, 0usize));
    let subject_bounds = Cell::new((0usize, 0usize));
    let graph_width = a.rows.div_ceil(a.graphs);
    let graph_count = a.rows.div_ceil(graph_width);
    let rows = (0..a.rows).map(|row| {
        let graph = row / graph_width;
        let n = row % graph_width;
        let graph = if graph + 1 == graph_count {
            DEFAULT_GRAPH
        } else {
            graph as u32
        };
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
        if graph_count > 64 && a.primary_polls.is_none() {
            let accumulate = |bounds: &Cell<(usize, usize)>, value| {
                let (max, variation) = bounds.get();
                bounds.set((max.max(value), variation | value));
            };
            accumulate(&subject_bounds, s);
            if !a.sparse {
                accumulate(&sparse_bounds, o);
            }
        }
        Statement {
            quad: [graph, s as u32, p as u32, o as u32],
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
    let primary_start = Cell::new(None::<Instant>);
    let validation_start = Cell::new(None::<Instant>);
    let polls = Cell::new(0);
    let before_primary = a.rows.div_ceil(256) + 2;
    let before_index = Cell::new(None);
    let after_index = Cell::new(None);
    let windows = a.rows.div_ceil(4096);
    let radix_polls = |(distance, variation): (usize, usize), spare: bool| {
        let passes = if distance == 0 {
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
            bytes * (2 * windows + 1) + usize::from(!spare && bytes > 1) * (1 + windows)
        };
        windows + passes
    };
    let predicates = || {
        if a.wide_predicates {
            predicate_bounds.get()
        } else if a.sparse {
            let max = (graph_width - 1).min(7);
            (max, max)
        } else {
            (0, 0)
        }
    };
    let deadline = a.deadline_ms.map(Duration::from_millis);
    let check = || -> Result<()> {
        let next = polls.get() + 1;
        polls.set(next);
        if next == before_primary {
            let primary_polls = a.primary_polls.unwrap_or_else(|| {
                if graph_count == 1 || a.rows < 4096 {
                    1
                } else if graph_count <= 64 {
                    2 * windows + 2
                } else if term_count <= a.rows / 4 {
                    1 + (64 * graph_width + 1).div_ceil(4096)
                        + 4 * windows
                        + 5 * term_count.div_ceil(4096)
                        + (2 * term_count).div_ceil(4096)
                } else {
                    1 + (64 * graph_width + 1).div_ceil(4096)
                        + radix_polls(subject_bounds.get(), true)
                        + radix_polls(predicates(), true)
                        + radix_polls(sparse_bounds.get(), true)
                }
            });
            before_index.set(Some(next + primary_polls));
            primary_start.set(Some(Instant::now()));
        }
        if before_index.get() == Some(next) {
            let index_polls = a.index_polls.unwrap_or_else(|| {
                if term_count <= a.rows / 8 {
                    1 + 4 * windows + 3 * term_count.div_ceil(4096)
                } else if a.rows < 4096 {
                    2
                } else {
                    radix_polls(sparse_bounds.get(), true) + radix_polls(predicates(), false) + 2
                }
            });
            after_index.set(Some(next + index_polls));
            index_start.set(Some(Instant::now()));
        }
        if after_index.get() == Some(next) {
            validation_start.set(Some(Instant::now()));
        }
        if (a.primary && before_index.get().is_some_and(|end| next > end))
            || (a.index && after_index.get().is_some_and(|end| next > end))
        {
            return Ok(());
        }
        let phase_start = if a.primary {
            primary_start.get()
        } else if a.index {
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
    let primary = primary_start.get().context("SPO phase was not reached")?;
    let before = index_start.get();
    let validated = validation_start.get();
    ensure!(
        a.primary || a.index || validated.is_some(),
        "final validator was not reached"
    );
    let index_end = if a.index && pack.is_err() {
        returned
    } else {
        validated.unwrap_or(returned)
    };
    let index_ms = before.map(|at| index_end.duration_since(at).as_secs_f64() * 1000.);
    let primary_ms = (if a.primary && pack.is_err() {
        returned
    } else {
        before.unwrap_or(returned)
    })
    .duration_since(primary)
    .as_secs_f64()
        * 1000.;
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
                        "elapsed_ms":elapsed.as_secs_f64()*1000.,"primary_ms":primary_ms,
                        "index_ms":index_ms,"final_ms":final_ms})
    );
    if let Some(path) = a.pack {
        built
            .context("--pack requires a complete build")?
            .save(&path)?;
    }
    Ok(())
}
