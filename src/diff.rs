//! Compare two independently built, trusted Pack v4 snapshots offline.
//! No delta is published until all requested observations have succeeded.
use crate::delivery::{Phase, Recipe};
use crate::engine::{OntologyEngine, controlled};
use anyhow::{Context, Result, ensure};
use ontokiln_compiler::Source;
use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4, View};
use serde::Serialize;
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::time::Instant;
use std::{
    cmp::Ordering,
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

#[derive(clap::Args, Debug)]
pub struct Files {
    /// Replay each deterministic SELECT/ASK against all three views.
    #[arg(long)]
    pub query: Vec<PathBuf>,
    /// Repeat for a set of external Turtle Shapes on each side.
    #[arg(long, requires = "after_shapes", conflicts_with = "embedded")]
    pub before_shapes: Vec<PathBuf>,
    #[arg(long, requires = "before_shapes", conflicts_with = "embedded")]
    pub after_shapes: Vec<PathBuf>,
    /// Compare the Shapes embedded in each Pack.
    #[arg(long)]
    pub embedded: bool,
    /// Optional build receipts for a verified, ordered user rule comparison.
    #[arg(long, requires = "after_recipe")]
    pub before_recipe: Option<PathBuf>,
    #[arg(long, requires = "before_recipe")]
    pub after_recipe: Option<PathBuf>,
    /// Examples per direction. Counts always include every difference.
    #[arg(long, default_value_t = 20)]
    pub samples: usize,
    /// Reject an oversized SELECT, never compare a truncated prefix.
    #[arg(long, default_value_t = 100_000)]
    pub max_rows: u64,
}

fn sha(bytes: &[u8]) -> String {
    format!("{:x}", Sha256::digest(bytes))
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

pub fn compare_answers(a: &Value, b: &Value, limit: usize) -> Result<Value> {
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

/// Both sides use either external documents or embedded Shapes. Missing
/// checks are distinct from successful checks with no violations.
pub enum Shapes<'a> {
    Embedded,
    External(&'a [Source], &'a [Source]),
}

pub struct Plan<'a> {
    /// A name and one frozen query text shared by both versions.
    pub queries: &'a [(String, String)],
    pub shapes: Option<Shapes<'a>>,
    pub recipes: Option<(&'a Recipe, &'a Recipe)>,
    pub samples: usize,
    /// Per execution (one side, one view). Only complete answers are compared.
    pub options: controlled::Options,
}
impl Default for Plan<'_> {
    fn default() -> Self {
        Self {
            queries: &[],
            shapes: None,
            recipes: None,
            samples: 20,
            options: controlled::Options {
                max_rows: Some(100_000),
                ..Default::default()
            },
        }
    }
}

fn identity(pack: &PackV4) -> Value {
    let meta = pack.metadata();
    json!({"profile":meta.profile_id,"source_tree_digest":meta.source_tree_digest,
        "semantic_fingerprint":meta.semantic_fingerprint,"quads":pack.quad_count()})
}

fn query(
    a: &OntologyEngine,
    b: &OntologyEngine,
    path: &str,
    text: &str,
    plan: &Plan<'_>,
) -> Result<Value> {
    let mut result = json!({"sha256":sha(text.as_bytes()),"path":path});
    for (name, view) in [
        ("asserted", View::Asserted),
        ("inferred", View::Inferred),
        ("closure", View::Closure),
    ] {
        let read = |engine: &OntologyEngine| -> Result<(Value, controlled::Report)> {
            let response = controlled::query(engine, text, view, &plan.options);
            ensure!(
                response.report.status == controlled::Status::Complete,
                "{path} {name}: {:?} {:?}",
                response.report.status,
                response.report.error
            );
            Ok((
                serde_json::from_slice(&response.answer.context("missing answer")?)?,
                response.report,
            ))
        };
        let (left, old) = read(a).context("before")?;
        let (right, new) = read(b).context("after")?;
        result[name] = compare_answers(&left, &right, plan.samples)?;
        result["metrics"][name] = json!({"before":old,"after":new});
    }
    Ok(result)
}

fn validate(engine: &OntologyEngine, sources: Option<&[Source]>) -> Result<(Value, Value, Phase)> {
    let start = Instant::now();
    let report = if let Some(s) = sources {
        ensure!(!s.is_empty(), "missing external Shapes");
        engine.validate_shape_sources(s, None, None, 64)?
    } else {
        engine.validate(None, None, None, 64)?
    };
    let phase = Phase::finish("validate", start);
    let digests: Vec<_> = sources
        .unwrap_or_default()
        .iter()
        .map(|s| &s.expected_sha256)
        .collect();
    Ok((
        json!({"shape_sha256":digests,"embedded":sources.is_none(),"targets":report["report"]["target_count"],
        "conforms":report["conforms"],"violations":report["violations"]}),
        report,
        phase,
    ))
}

/// Compare resident snapshots without loading or mutating either one.
/// Does not claim that a changed input caused any particular changed answer.
pub fn compare(a: &OntologyEngine, b: &OntologyEngine, plan: &Plan<'_>) -> Result<Value> {
    let (old, new) = (a.pack(), b.pack());
    let documents = |p: &PackV4| {
        p.metadata()
            .documents
            .iter()
            .map(|d| json!(d))
            .collect::<Vec<_>>()
    };
    let docs = bag(&documents(old), &documents(new), plan.samples)?;
    let rules = if let Some((x, y)) = plan.recipes {
        x.explainer(old).context("before recipe")?;
        y.explainer(new).context("after recipe")?;
        let names = |r: &Recipe| {
            r.rules.iter().map(|rule|json!({"id":rule.rule_id,"sha256":sha(&serde_json::to_vec(rule).expect("serializable rule"))})).collect::<Vec<_>>()
        };
        let (l, r) = (names(x), names(y));
        json!({"user_rules":bag(&l,&r,plan.samples)?,"sequence_changed":l!=r})
    } else {
        Value::Null
    };
    let start = Instant::now();
    let changes = facts(old, new, plan.samples);
    let phase = Phase::finish("compare_facts", start);
    let queries = plan
        .queries
        .iter()
        .map(|(name, text)| query(a, b, name, text, plan))
        .collect::<Result<Vec<_>>>()?;
    let shacl = if let Some(mode) = &plan.shapes {
        let (before, after) = match mode {
            Shapes::Embedded => (None, None),
            Shapes::External(x, y) => (Some(*x), Some(*y)),
        };
        let (x, l, old_time) = validate(a, before).context("before Shapes")?;
        let (y, r, new_time) = validate(b, after).context("after Shapes")?;
        let left = l["report"]["violations"]
            .as_array()
            .context("before report")?;
        let right = r["report"]["violations"]
            .as_array()
            .context("after report")?;
        json!({"before":x,"after":y,"violations":bag(left,right,plan.samples)?,
               "metrics":{"before":old_time,"after":new_time}})
    } else {
        Value::Null
    };
    Ok(
        json!({"format":"ontokiln-pack-diff/v1","before":identity(old),"after":identity(new),
        "blank_nodes":"local-labels-only","samples_per_direction":plan.samples,
        "documents":docs,"rules":rules,"facts":changes,"queries":queries,"shacl":shacl,
        "metrics":{"facts":phase}}),
    )
}

fn sources(paths: &[PathBuf]) -> Result<Vec<Source>> {
    paths
        .iter()
        .enumerate()
        .map(|(i, path)| {
            Ok(Source {
                expected_sha256: sha(&fs::read(path)?),
                path: path.clone(),
                document_id: format!("shapes-{i}"),
                format: "turtle".into(),
                base_iri: None,
            })
        })
        .collect()
}

fn load(path: &Path) -> Result<(OntologyEngine, String, Phase)> {
    let start = Instant::now();
    let bytes = fs::read(path).with_context(|| path.display().to_string())?;
    let engine = OntologyEngine::from_pack(PackV4::from_bytes(&bytes)?)?;
    let digest = sha(&bytes);
    drop(bytes);
    Ok((engine, digest, Phase::finish("load_and_hash", start)))
}

/// A file-based adapter for the CLI and the legacy example.
pub fn compare_files(before: &Path, after: &Path, files: &Files) -> Result<Value> {
    ensure!(
        files.before_shapes.is_empty() == files.after_shapes.is_empty()
            && (!files.embedded || files.before_shapes.is_empty()),
        "invalid Shapes selection"
    );
    let queries = files
        .query
        .iter()
        .map(|p| Ok((p.display().to_string(), fs::read_to_string(p)?)))
        .collect::<Result<Vec<_>>>()?;
    let (x, y) = (
        sources(&files.before_shapes)?,
        sources(&files.after_shapes)?,
    );
    let shapes = if files.embedded {
        Some(Shapes::Embedded)
    } else if x.is_empty() {
        None
    } else {
        Some(Shapes::External(&x, &y))
    };
    let recipes = match (&files.before_recipe, &files.after_recipe) {
        (Some(l), Some(r)) => Some((Recipe::read(l)?, Recipe::read(r)?)),
        (None, None) => None,
        _ => anyhow::bail!("both rule receipts required"),
    };
    let (a, first, load_a) = load(before).context("before")?;
    let (b, second, load_b) = load(after).context("after")?;
    let plan = Plan {
        queries: &queries,
        shapes,
        recipes: recipes.as_ref().map(|(l, r)| (l, r)),
        samples: files.samples,
        options: controlled::Options {
            max_rows: Some(files.max_rows),
            ..Default::default()
        },
    };
    let mut result = compare(&a, &b, &plan)?;
    result["before"]["pack_sha256"] = json!(first);
    result["after"]["pack_sha256"] = json!(second);
    result["metrics"]["load"] = json!({"before":load_a,"after":load_b});
    Ok(result)
}
