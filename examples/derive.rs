//! Request proofs from a real OntoKiln snapshot. This example is outside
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

#[path = "replay/backchain.rs"]
mod backchain;
#[path = "replay/batch.rs"]
mod batch;
#[path = "replay/snapshot.rs"]
mod snapshot;

const MAX_BYTES: usize = 65_536;
const MAX_ITEMS: usize = 256;
type Fact = (Option<String>, String, String, String);

#[derive(Parser)]
#[command(about = "Emit candidate certificates for requested Pack facts")]
struct Request {
    context: PathBuf,
    target: PathBuf,
    /// Read one target per line, sharing a snapshot across all requests.
    #[arg(long)]
    batch: bool,
    /// Save a new snapshot only after every target produced a certificate.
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
    predicate: Option<String>,
    rules: Option<Vec<CustomRule>>,
    sources: Vec<(String, Fact)>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CustomRule {
    id: String,
    head: [String; 3],
    body: Vec<[String; 3]>,
}

#[derive(Serialize)]
struct Certificate<'a> {
    sha256: &'a str,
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
        rule: String,
        refs: Vec<usize>,
        bindings: Vec<(String, String)>,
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

fn read(path: &Path, max: usize) -> Result<Vec<u8>, Failure> {
    let mut bytes = Vec::new();
    File::open(path)
        .with_context(|| format!("open {}", path.display()))?
        .take((max + 1) as u64)
        .read_to_end(&mut bytes)
        .context("read request")?;
    if bytes.len() > max {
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

fn iri(s: &str) -> bool {
    urn(s)
        || matches!(
            s,
            "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
                | "http://www.w3.org/2000/01/rdf-schema#subClassOf"
                | "http://www.w3.org/2000/01/rdf-schema#subPropertyOf"
                | "http://www.w3.org/2000/01/rdf-schema#domain"
                | "http://www.w3.org/2000/01/rdf-schema#range"
        )
}

fn parse_context(bytes: &[u8]) -> Result<Context, Failure> {
    // Serde structs also admit positional arrays. Check the JSON object
    // boundaries (including nested rules), then decode the original bytes
    // so that duplicate fields cannot disappear into a map.
    // Skip the potentially large source table in this structural pass.
    #[derive(Deserialize)]
    struct Envelope {
        #[serde(rename = "sources")]
        _sources: serde::de::IgnoredAny,
        #[serde(flatten)]
        header: BTreeMap<String, serde_json::Value>,
    }
    let envelope: Envelope = serde_json::from_slice(bytes).map_err(|_| Failure::Invalid)?;
    if envelope.header.len() != 3
        || envelope
            .header
            .get("rules")
            .and_then(serde_json::Value::as_array)
            .is_some_and(|rs| rs.iter().any(|r| !r.is_object()))
    {
        return Err(Failure::Invalid);
    }
    let ctx: Context = serde_json::from_slice(bytes).map_err(|_| Failure::Invalid)?;
    match ctx.profile.as_str() {
        "transitive-iri-v1" if ctx.predicate.is_none() => Err(Failure::Invalid),
        "rdfs-supported-v1" | "datalog-iri-v1" if ctx.rules.is_none() => Err(Failure::Invalid),
        _ => Ok(ctx),
    }
}

fn valid_rule(rule: &CustomRule) -> bool {
    let token = |s: &String| {
        s.strip_prefix('?').map_or_else(
            || iri(s),
            |name| !name.is_empty() && name.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_'),
        )
    };
    !rule.id.is_empty()
        && rule
            .id
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || b"_.-".contains(&c))
        && (1..=2).contains(&rule.body.len())
        && rule.body.iter().flatten().all(token)
        && rule.head.iter().all(|t| {
            token(t) && (!t.starts_with('?') || rule.body.iter().flatten().any(|b| b == t))
        })
}

type IriCheck = fn(&str) -> bool;

fn supported((g, s, p, o): &Fact, valid_iri: IriCheck) -> bool {
    g.as_deref().is_none_or(urn) && valid_iri(s) && valid_iri(p) && valid_iri(o)
}

fn context_scope(ctx: &Context, max_sources: usize) -> Result<IriCheck, Failure> {
    let rules = ctx.rules.as_deref().unwrap_or_default();
    if ctx.sources.len() > max_sources
        || rules.len() > MAX_ITEMS
        || rules.iter().any(|r| r.body.len() > MAX_ITEMS)
    {
        return Err(Failure::Exhausted);
    }
    if ctx.sources.iter().any(|(id, _)| id.is_empty()) {
        return Err(Failure::Invalid);
    }
    let mut names = std::collections::BTreeSet::new();
    let valid_iri = match ctx.profile.as_str() {
        "transitive-iri-v1" if ctx.predicate.as_deref().is_some_and(urn) => urn,
        "rdfs-supported-v1" if ctx.graph.is_none() => iri,
        "datalog-iri-v1" if !rules.is_empty() => iri,
        _ => return Err(Failure::Unsupported),
    };
    if rules.len() > 16
        || !rules.iter().all(|r| valid_rule(r) && names.insert(&r.id))
        || !ctx.graph.as_deref().is_none_or(urn)
        || ctx.sources.iter().any(|(_, q)| !supported(q, valid_iri))
    {
        return Err(Failure::Unsupported);
    }
    Ok(valid_iri)
}

fn scope(ctx: &Context, target: &Fact) -> Result<(), Failure> {
    if !supported(target, context_scope(ctx, MAX_ITEMS)?) {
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

fn word(pack: &PackV4, id: u32) -> Result<String> {
    let name = pack
        .term(id)
        .and_then(|t| t.strip_prefix('<')?.strip_suffix('>'))
        .filter(|name| iri(name))
        .context("unexpected term in snapshot")?;
    Ok(name.to_owned())
}
fn fact(pack: &PackV4, [g, s, p, o]: Quad) -> Result<Fact> {
    Ok((
        (g != DEFAULT_GRAPH).then(|| word(pack, g)).transpose()?,
        word(pack, s)?,
        word(pack, p)?,
        word(pack, o)?,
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
    prepared: Option<&ontokiln::engine::explain::Explainer<'_>>,
    target: &Fact,
    limit: usize,
) -> Result<Vec<Step>, Failure> {
    let q = ids(pack, target).ok_or(Failure::NotFound)?;
    let row = lookup(pack, q).ok_or(Failure::NotFound)?;
    if ctx.rules.is_some() && !pack.is_asserted(row) {
        return backchain::derive(
            prepared.context("missing rule program")?,
            target,
            limit,
            backchain::MAX_VISITS,
        );
    }
    let rows = if pack.is_asserted(row) {
        vec![row]
    } else {
        if target.0 != ctx.graph || ctx.predicate.as_ref() != Some(&target.2) {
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
            rule: "transitive".into(),
            refs: vec![i - 1, i],
            bindings: vec![
                ("x".into(), head.1.clone()),
                ("y".into(), middle),
                ("z".into(), head.3.clone()),
            ],
            fact: head,
        });
    }
    ensure!(prefix == q, "unexpected final conclusion");
    Ok(steps)
}

// Only the immutable snapshot, rule set and digest are shared. Every call
// starts a fresh search with its own work and certificate limits.
struct Generator<'a> {
    pack: &'a PackV4,
    context: &'a Context,
    prepared: Option<ontokiln::engine::explain::Explainer<'a>>,
    digest: String,
    limit: usize,
}

impl Generator<'_> {
    fn certificate(&self, target: &Fact) -> Result<Vec<u8>, Failure> {
        let proof = Certificate {
            sha256: &self.digest,
            steps: explain(
                self.pack,
                self.context,
                self.prepared.as_ref(),
                target,
                self.limit,
            )?,
        };
        let output = serde_json::to_vec(&proof).context("encode certificate")?;
        if output.len() > MAX_BYTES {
            return Err(Failure::Exhausted);
        }
        Ok(output)
    }
}

fn generate(request: Request) -> Result<Vec<u8>, Failure> {
    if request.limit > MAX_ITEMS {
        return Err(Failure::Exhausted);
    }
    let max = if request.batch {
        batch::MAX_BYTES
    } else {
        MAX_BYTES
    };
    let bytes = read(&request.context, max)?;
    let ctx = parse_context(&bytes)?;
    let targets = read(&request.target, max)?;
    let goals = if request.batch {
        batch::Goals::parse(&ctx, &targets)?
    } else {
        let target = serde_json::from_slice(&targets).map_err(|_| Failure::Invalid)?;
        scope(&ctx, &target)?;
        batch::Goals::One(target)
    };
    let (engine, rules) = snapshot::open(&ctx, request.load_pack.as_deref())?;
    let generator = Generator {
        pack: engine.pack(),
        context: &ctx,
        prepared: ctx
            .rules
            .as_ref()
            .map(|_| backchain::prepare(engine.pack(), &rules))
            .transpose()?,
        digest: format!("{:x}", Sha256::digest(&bytes)),
        limit: request.limit,
    };
    let (output, complete) = match goals {
        batch::Goals::One(target) => (generator.certificate(&target)?, true),
        batch::Goals::Many(lines, valid_iri) => batch::generate(&generator, lines, valid_iri)?,
    };
    if complete && let Some(dest) = request.save_pack {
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
            predicate: Some("urn:p".into()),
            rules: None,
            sources,
        };
        let (engine, _) = snapshot::open(&ctx, None)?;
        for (x, row) in dist.iter().enumerate() {
            for (y, &length) in row.iter().enumerate() {
                let goal = edge(x, y);
                let request = |limit| explain(engine.pack(), &ctx, None, &goal, limit);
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
