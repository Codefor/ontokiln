//! Compare two independently built, trusted Pack v4 snapshots offline.
//! No delta is published until all requested observations have succeeded.
use anyhow::{Context, Result, ensure};
use clap::Parser;
use ontokiln::engine::{OntologyEngine, controlled};
use ontokiln_compiler::Source;
use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4, View};
use serde::Serialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    cmp::Ordering,
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(Parser)]
struct Args {
    #[arg(long)]
    before: PathBuf,
    #[arg(long)]
    after: PathBuf,
    /// Replay each deterministic SELECT/ASK against all three views.
    #[arg(long)]
    query: Vec<PathBuf>,
    /// Repeat for a set of external Turtle Shapes on each side.
    #[arg(long, requires = "after_shapes", conflicts_with = "embedded")]
    before_shapes: Vec<PathBuf>,
    #[arg(long, requires = "before_shapes", conflicts_with = "embedded")]
    after_shapes: Vec<PathBuf>,
    /// Compare the Shapes embedded in each Pack.
    #[arg(long)]
    embedded: bool,
    /// Examples per direction. Counts always include every difference.
    #[arg(long, default_value_t = 20)]
    samples: usize,
    /// Reject an oversized SELECT, never compare a truncated prefix.
    #[arg(long, default_value_t = 100_000)]
    max_rows: u64,
}

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
}

fn load(path: &Path) -> Result<(OntologyEngine, Value)> {
    let bytes = fs::read(path).with_context(|| path.display().to_string())?;
    let pack = PackV4::from_bytes(&bytes)?;
    let meta = pack.metadata();
    let identity = json!({
        "pack_sha256":sha(&bytes), "profile":meta.profile_id,
        "source_tree_digest":meta.source_tree_digest,
        "semantic_fingerprint":meta.semantic_fingerprint,
        "quads": pack.quad_count()
    });
    Ok((OntologyEngine::from_pack(pack)?, identity))
}

#[derive(Default, Serialize)]
struct Changes {
    count: usize,
    samples: Vec<Value>,
}

impl Changes {
    fn record(&mut self, limit: usize, row: impl Serialize) {
        self.count += 1;
        if self.samples.len() < limit {
            self.samples.push(json!(row));
        }
    }
}

#[derive(Default, Serialize)]
struct Delta {
    removed: Changes,
    added: Changes,
}

// Pack validates GSPO order and lexical dictionary order on load. Compare
// actual spellings, never IDs across Packs. DEFAULT sorts after named graphs.
type Key<'a> = (bool, [Option<&'a str>; 4]);
fn key(pack: &PackV4, row: usize) -> Option<Key<'_>> {
    let q = pack.quad(row)?;
    Some((q[0] == DEFAULT_GRAPH, q.map(|id| pack.term(id))))
}

fn facts(a: &PackV4, b: &PackV4, limit: usize) -> Value {
    let mut asserted = Delta::default();
    let mut inferred = Delta::default();
    let mut closure = Delta::default();
    let (mut i, mut j) = (0, 0);
    loop {
        let (left, right) = (key(a, i), key(b, j));
        let order = match (&left, &right) {
            (None, None) => break,
            (Some(_), None) => Ordering::Less,
            (None, Some(_)) => Ordering::Greater,
            (Some(l), Some(r)) => l.cmp(r),
        };
        let old = (order != Ordering::Greater).then(|| a.is_asserted(i));
        let new = (order != Ordering::Less).then(|| b.is_asserted(j));
        if old != new {
            let row = left.filter(|_| old.is_some()).or(right).unwrap().1;
            if let Some(explicit) = old {
                let view = if explicit {
                    &mut asserted
                } else {
                    &mut inferred
                };
                view.removed.record(limit, row);
                if new.is_none() {
                    closure.removed.record(limit, row);
                }
            }
            if let Some(explicit) = new {
                let view = if explicit {
                    &mut asserted
                } else {
                    &mut inferred
                };
                view.added.record(limit, row);
                if old.is_none() {
                    closure.added.record(limit, row);
                }
            }
        }
        i += usize::from(old.is_some());
        j += usize::from(new.is_some());
    }
    json!({"asserted":asserted,"inferred":inferred,"closure":closure})
}

// Preserve multiplicities, literal datatypes, language tags and unbound slots.
fn bag(a: &[Value], b: &[Value], limit: usize) -> Result<Delta> {
    let mut counts = BTreeMap::<String, isize>::new();
    for (rows, sign) in [(a, -1), (b, 1)] {
        for row in rows {
            let mut normalized = row.clone();
            normalized.sort_all_objects();
            *counts
                .entry(serde_json::to_string(&normalized)?)
                .or_default() += sign;
        }
    }
    let mut delta = Delta::default();
    for (key, count) in counts {
        let output = if count < 0 {
            &mut delta.removed
        } else {
            &mut delta.added
        };
        let n = count.unsigned_abs();
        output.count += n;
        let take = n.min(limit.saturating_sub(output.samples.len()));
        if take > 0 {
            let row: Value = serde_json::from_str(&key)?;
            output.samples.extend(std::iter::repeat_n(row, take));
        }
    }
    Ok(delta)
}

fn compare_answers(a: &Value, b: &Value, limit: usize) -> Result<Value> {
    if let (Some(x), Some(y)) = (a["boolean"].as_bool(), b["boolean"].as_bool()) {
        return Ok(json!({"before":x,"after":y,"changed":x!=y}));
    }
    ensure!(
        a["head"]["vars"] == b["head"]["vars"],
        "SELECT projection mismatch"
    );
    let x = a["results"]["bindings"]
        .as_array()
        .context("missing SELECT rows")?;
    let y = b["results"]["bindings"]
        .as_array()
        .context("missing SELECT rows")?;
    Ok(
        json!({"vars":a["head"]["vars"], "before":x.len(), "after":y.len(),
        "rows":bag(x,y,limit)?, "sequence_changed":x!=y}),
    )
}

fn query(a: &OntologyEngine, b: &OntologyEngine, path: &Path, args: &Args) -> Result<Value> {
    let text = fs::read_to_string(path)?;
    let opts = controlled::Options {
        max_rows: Some(args.max_rows),
        ..Default::default()
    };
    let mut result = json!({"sha256":sha(text.as_bytes()),"path":path});
    for (name, view) in [
        ("asserted", View::Asserted),
        ("inferred", View::Inferred),
        ("closure", View::Closure),
    ] {
        let read = |engine: &OntologyEngine| -> Result<Value> {
            let response = controlled::query(engine, &text, view, &opts);
            ensure!(
                response.report.status == controlled::Status::Complete,
                "{} {name}: {:?} {:?}",
                path.display(),
                response.report.status,
                response.report.error
            );
            Ok(serde_json::from_slice(
                &response.answer.context("missing answer")?,
            )?)
        };
        result[name] = compare_answers(
            &read(a).context("before")?,
            &read(b).context("after")?,
            args.samples,
        )?;
    }
    Ok(result)
}

fn validate(engine: &OntologyEngine, files: &[PathBuf]) -> Result<(Value, Value)> {
    let mut sources = Vec::new();
    let mut digests = Vec::new();
    for (i, path) in files.iter().enumerate() {
        let digest = sha(&fs::read(path)?);
        digests.push(digest.clone());
        sources.push(Source {
            path: path.clone(),
            document_id: format!("shapes-{i}"),
            expected_sha256: digest,
            format: "turtle".into(),
            base_iri: None,
        });
    }
    let report = if files.is_empty() {
        engine.validate(None, None, None, 64)?
    } else {
        engine.validate_shape_sources(&sources, None, None, 64)?
    };
    let summary = json!({"shape_sha256":digests,"embedded":files.is_empty(),"targets":report["report"]["target_count"],
        "conforms":report["conforms"],"violations":report["violations"]});
    Ok((summary, report))
}

fn compare(args: &Args) -> Result<Value> {
    let (a, before) = load(&args.before).context("before")?;
    let (b, after) = load(&args.after).context("after")?;
    let changes = facts(a.pack(), b.pack(), args.samples);
    let queries = args
        .query
        .iter()
        .map(|path| query(&a, &b, path, args))
        .collect::<Result<Vec<_>>>()?;
    let shacl = if args.embedded || !args.before_shapes.is_empty() {
        let (x, l) = validate(&a, &args.before_shapes).context("before Shapes")?;
        let (y, r) = validate(&b, &args.after_shapes).context("after Shapes")?;
        let left = l["report"]["violations"]
            .as_array()
            .context("before report")?;
        let right = r["report"]["violations"]
            .as_array()
            .context("after report")?;
        json!({"before":x,"after":y,"violations":bag(left,right,args.samples)?})
    } else {
        Value::Null
    };
    Ok(
        json!({"format":"ontokiln-pack-diff/v1","before":before,"after":after,
        "blank_nodes":"local-labels-only","samples_per_direction":args.samples,
        "facts":changes,"queries":queries,"shacl":shacl}),
    )
}

fn main() -> Result<()> {
    println!("{}", compare(&Args::parse())?);
    Ok(())
}

#[cfg(test)]
#[path = "pack_diff/tests.rs"]
mod tests;
