//! Request one proof from a real OntoKiln snapshot. This example is outside
//! the engine: normal builds and reads do not record a derivation history.
use anyhow::{Context as _, Result, ensure};
use clap::Parser;
use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4, Quad, View};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, VecDeque},
    fs::File,
    io::{Read, Write},
    path::{Path, PathBuf},
    process::ExitCode,
};

#[path = "replay/snapshot.rs"]
mod snapshot;

const MAX_BYTES: usize = 65_536;
const MAX_ITEMS: usize = 256;
type Fact = (Option<String>, String, String, String);

#[derive(Parser)]
#[command(about = "Emit one transitive-iri-v1 certificate as JSON on stdout")]
struct Request {
    context: PathBuf,
    target: PathBuf,
    /// Save the newly built snapshot to a new path after producing the proof.
    #[arg(long, conflicts_with = "load_pack")]
    save_pack: Option<PathBuf>,
    /// Use a trusted snapshot from a previous run instead of rebuilding.
    #[arg(long)]
    load_pack: Option<PathBuf>,
    /// Maximum number of leaf and rule steps, inclusive.
    #[arg(long, default_value_t = 64)]
    limit: usize,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Context {
    profile: String,
    // Required even when null (the physical default graph).
    #[serde(deserialize_with = "Deserialize::deserialize")]
    graph: Option<String>,
    predicate: String,
    sources: Vec<(String, Fact)>,
}

#[derive(Serialize)]
struct Certificate {
    sha256: String,
    steps: Vec<Step>,
}

#[derive(Serialize)]
#[serde(untagged)]
enum Step {
    Leaf {
        document: String,
        fact: Fact,
    },
    Apply {
        rule: &'static str,
        refs: [usize; 2],
        bindings: [(&'static str, String); 3],
        fact: Fact,
    },
}

// Keep the checker independent: these categories describe generation only.
#[derive(Debug)]
enum Failure {
    Invalid,
    Unsupported,
    Exhausted,
    NotFound,
    Engine(anyhow::Error),
}

impl From<anyhow::Error> for Failure {
    fn from(e: anyhow::Error) -> Self {
        Self::Engine(e)
    }
}

fn read(path: &Path) -> Result<Vec<u8>, Failure> {
    let mut bytes = Vec::new();
    File::open(path)
        .with_context(|| format!("open {}", path.display()))?
        .take((MAX_BYTES + 1) as u64)
        .read_to_end(&mut bytes)
        .context("read request")?;
    if bytes.len() > MAX_BYTES {
        return Err(Failure::Exhausted);
    }
    Ok(bytes)
}

fn urn(s: &str) -> bool {
    s.strip_prefix("urn:").is_some_and(|name| {
        !name.is_empty()
            && name
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"-._:".contains(&c))
    })
}

fn supported((g, s, p, o): &Fact) -> bool {
    g.as_deref().is_none_or(urn) && urn(s) && urn(p) && urn(o)
}

fn scope(ctx: &Context, target: &Fact) -> Result<(), Failure> {
    if ctx.sources.len() > MAX_ITEMS {
        return Err(Failure::Exhausted);
    }
    if ctx.sources.iter().any(|(id, _)| id.is_empty()) {
        return Err(Failure::Invalid);
    }
    if ctx.profile != "transitive-iri-v1"
        || !ctx.graph.as_deref().is_none_or(urn)
        || !urn(&ctx.predicate)
        || !supported(target)
        || ctx.sources.iter().any(|(_, q)| !supported(q))
    {
        return Err(Failure::Unsupported);
    }
    if ctx.sources.is_empty() {
        return Err(Failure::NotFound);
    }
    Ok(())
}

fn ids(pack: &PackV4, (g, s, p, o): &Fact) -> Option<Quad> {
    let term = |x: &str| pack.term_id(&format!("<{x}>"));
    Some([
        match g {
            None => DEFAULT_GRAPH,
            Some(x) => term(x)?,
        },
        term(s)?,
        term(p)?,
        term(o)?,
    ])
}

fn fact(pack: &PackV4, [g, s, p, o]: Quad) -> Result<Fact> {
    let iri = |id| -> Result<String> {
        let name = pack
            .term(id)
            .and_then(|t| t.strip_prefix('<')?.strip_suffix('>'))
            .filter(|name| urn(name))
            .context("unexpected term in snapshot")?;
        Ok(name.to_owned())
    };
    Ok((
        (g != DEFAULT_GRAPH).then(|| iri(g)).transpose()?,
        iri(s)?,
        iri(p)?,
        iri(o)?,
    ))
}

fn lookup(pack: &PackV4, [g, s, p, o]: Quad) -> Option<usize> {
    pack.matching(Some(s), Some(p), Some(o), Some(g), View::Closure)
        .next()
        .map(|(row, _)| row)
}

// Search backwards from the object using the POS index. Only asserted
// physical edges can justify a leaf. An inferred shortcut is not a source.
// Test the start before pruning visited nodes: x -> x needs a real cycle.
fn path(pack: &PackV4, [g, start, p, goal]: Quad) -> Result<Vec<usize>> {
    let mut queue = VecDeque::from([goal]);
    let mut next = BTreeMap::new();
    while let Some(node) = queue.pop_front() {
        for (row, [_, pred, _, _]) in
            pack.matching(None, Some(p), Some(node), Some(g), View::Asserted)
        {
            if pred == start {
                let mut rows = vec![row];
                let mut current = node;
                while current != goal {
                    let &(edge, dest) = next.get(&current).context("missing path suffix")?;
                    rows.push(edge);
                    current = dest;
                }
                return Ok(rows);
            }
            if pred != goal
                && let std::collections::btree_map::Entry::Vacant(entry) = next.entry(pred)
            {
                entry.insert((row, node));
                queue.push_back(pred);
            }
        }
    }
    anyhow::bail!("snapshot contains a conclusion without an asserted path")
}

fn leaf(pack: &PackV4, row: usize) -> Result<(Quad, Step)> {
    ensure!(
        pack.is_asserted(row),
        "inferred premise has no explicit source"
    );
    let q = pack.quad(row).context("missing premise")?;
    let source = *pack
        .sources(row)
        .and_then(|ids| ids.first())
        .context("missing source")?;
    let doc = pack
        .metadata()
        .documents
        .get(source as usize)
        .context("missing document")?;
    Ok((
        q,
        Step::Leaf {
            document: doc.document_id.clone(),
            fact: fact(pack, q)?,
        },
    ))
}

fn explain(
    pack: &PackV4,
    ctx: &Context,
    target: &Fact,
    limit: usize,
) -> Result<Vec<Step>, Failure> {
    let q = ids(pack, target).ok_or(Failure::NotFound)?;
    let row = lookup(pack, q).ok_or(Failure::NotFound)?;
    let rows = if pack.is_asserted(row) {
        vec![row]
    } else {
        if target.0 != ctx.graph || target.2 != ctx.predicate {
            return Err(Failure::Unsupported);
        }
        path(pack, q)?
    };
    // k leaves plus k-1 applications. Reject the entire proof before emission.
    if rows.len() > limit.div_ceil(2) {
        return Err(Failure::Exhausted);
    }
    Ok(render(pack, q, &rows)?)
}

fn render(pack: &PackV4, q: Quad, rows: &[usize]) -> Result<Vec<Step>> {
    let (mut prefix, first) = leaf(pack, rows[0])?;
    let mut steps = vec![first];
    for &edge in &rows[1..] {
        let (right, premise) = leaf(pack, edge)?;
        let [g, x, p, y] = prefix;
        let z = right[3];
        ensure!(right == [g, y, p, z], "broken transitive chain");
        prefix = [g, x, p, z];
        ensure!(
            lookup(pack, prefix).is_some(),
            "missing intermediate conclusion"
        );
        let head = fact(pack, prefix)?;
        let middle = fact(pack, right)?.1;
        let i = steps.len();
        steps.push(premise);
        steps.push(Step::Apply {
            rule: "transitive",
            refs: [i - 1, i],
            bindings: [("x", head.1.clone()), ("y", middle), ("z", head.3.clone())],
            fact: head,
        });
    }
    ensure!(prefix == q, "unexpected final conclusion");
    Ok(steps)
}

fn generate(request: Request) -> Result<Vec<u8>, Failure> {
    if request.limit > MAX_ITEMS {
        return Err(Failure::Exhausted);
    }
    let bytes = read(&request.context)?;
    // Serde also permits positional arrays for structs. Lean requires an
    // object with explicit field names, including the graph when it is null.
    if bytes.iter().find(|b| !b.is_ascii_whitespace()) != Some(&b'{') {
        return Err(Failure::Invalid);
    }
    let ctx = serde_json::from_slice(&bytes).map_err(|_| Failure::Invalid)?;
    let target = serde_json::from_slice(&read(&request.target)?).map_err(|_| Failure::Invalid)?;
    scope(&ctx, &target)?;
    let engine = snapshot::open(&ctx, request.load_pack.as_deref())?;
    let proof = Certificate {
        sha256: format!("{:x}", Sha256::digest(&bytes)),
        steps: explain(engine.pack(), &ctx, &target, request.limit)?,
    };
    let output = serde_json::to_vec(&proof).context("encode certificate")?;
    if output.len() > MAX_BYTES {
        return Err(Failure::Exhausted);
    }
    if let Some(dest) = request.save_pack {
        // Save in the destination directory and publish without ever replacing
        // an existing file, even for concurrent requests or dangling symlinks.
        let parent = dest
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(Path::new("."));
        let stage = tempfile::tempdir_in(parent).context("stage Pack")?;
        let file = stage.path().join("snapshot.pack");
        engine.save_pack(&file)?;
        std::fs::hard_link(file, dest).context("publish new Pack")?;
    }
    Ok(output)
}

fn main() -> ExitCode {
    let (code, message) = match generate(Request::parse()) {
        Ok(data) => match std::io::stdout().lock().write_all(&data) {
            Ok(()) => return ExitCode::SUCCESS,
            Err(err) => (5, format!("error: {err}")),
        },
        Err(Failure::Invalid) => (1, "invalid".into()),
        Err(Failure::Unsupported) => (2, "unsupported".into()),
        Err(Failure::Exhausted) => (3, "exhausted".into()),
        Err(Failure::NotFound) => (4, "not-found".into()),
        Err(Failure::Engine(e)) => (5, format!("error: {e:#}")),
    };
    eprintln!("{message}");
    ExitCode::from(code)
}

#[test]
fn shortest_witness_for_every_nonempty_three_node_graph() -> Result<()> {
    // Floyd-Warshall on explicit input only. There is no length-zero proof:
    // leave the diagonal infinite until an actual cycle reaches it.
    let edges = [
        (0, 0),
        (0, 1),
        (0, 2),
        (1, 0),
        (1, 1),
        (1, 2),
        (2, 0),
        (2, 1),
        (2, 2),
    ];
    let edge = |x, y| (None, format!("urn:{x}"), "urn:p".into(), format!("urn:{y}"));
    const INF: usize = usize::MAX / 2;
    for mask in 1..(1 << edges.len()) {
        let mut dist = [[INF; 3]; 3];
        let mut sources = Vec::new();
        for (bit, &(x, y)) in edges.iter().enumerate() {
            if mask & (1 << bit) != 0 {
                dist[x][y] = 1;
                sources.push(("D".into(), edge(x, y)));
            }
        }
        for k in 0..3 {
            for x in 0..3 {
                for y in 0..3 {
                    dist[x][y] = dist[x][y].min(dist[x][k] + dist[k][y]);
                }
            }
        }
        let ctx = Context {
            profile: "transitive-iri-v1".into(),
            graph: None,
            predicate: "urn:p".into(),
            sources,
        };
        let engine = snapshot::open(&ctx, None)?;
        for (x, row) in dist.iter().enumerate() {
            for (y, &length) in row.iter().enumerate() {
                let goal = edge(x, y);
                let request = |limit| explain(engine.pack(), &ctx, &goal, limit);
                if length == INF {
                    assert!(
                        matches!(request(64), Err(Failure::NotFound)),
                        "{mask} {goal:?}"
                    );
                } else {
                    let n = 2 * length - 1;
                    assert_eq!(request(n).unwrap().len(), n, "{mask} {goal:?}");
                    assert!(
                        matches!(request(n - 1), Err(Failure::Exhausted)),
                        "{mask} {goal:?}"
                    );
                }
            }
        }
    }
    Ok(())
}
