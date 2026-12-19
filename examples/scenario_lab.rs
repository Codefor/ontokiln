//! Boolean scenario fixture over the ordinary, immutable Pack v4 Overlay API.
//! No evaluator callbacks, service, rule engine or write-back.
use anyhow::{Context, Result, ensure};
use clap::{ArgGroup, Parser};
use ontokiln::engine::{DerivedOptions, OntologyEngine};
use ontokiln_compiler::Source;
use ontokiln_pack::v4::View;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
};

const NS: &str = "urn:ontokiln:lab:";
const CHOOSE: &str = include_str!("scenarios/choose.rq");
const TRACE: &str = include_str!("scenarios/trace.rq");
const FIELDS: &str =
    "PREFIX x: <urn:ontokiln:lab:> SELECT DISTINCT ?field WHERE { ?field a x:SourceField }";
const FLAGS: &str =
    "PREFIX x: <urn:ontokiln:lab:> SELECT DISTINCT ?flag WHERE { x:Checkout x:flag ?flag }";
type Flags = BTreeMap<String, bool>;
type Names = BTreeSet<String>;

#[derive(Parser)]
#[command(group(ArgGroup::new("action").required(true).args(["compare","case","sources","impact"])))]
struct Args {
    #[arg(long)]
    pack: Option<PathBuf>,
    /// Require this snapshot and scenario program identity.
    #[arg(long)]
    expect: Option<String>,
    /// Check every frozen question against cases.json.
    #[arg(long)]
    compare: bool,
    #[arg(long)]
    case: Option<String>,
    /// Ask which fields contribute to a view.
    #[arg(long)]
    sources: Option<String>,
    /// Ask which views depend on a field.
    #[arg(long)]
    impact: Option<String>,
    /// Bind a Boolean flag, e.g. partner=true. Omitted inputs remain unknown.
    #[arg(long,conflicts_with_all=["case","compare"])]
    flag: Vec<String>,
    #[arg(long)]
    trace: bool,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Case {
    id: String,
    sources: Option<String>,
    impact: Option<String>,
    context: Flags,
    certain: Names,
    possible: Names,
}

fn build() -> Result<OntologyEngine> {
    let paths = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("examples/scenarios/ontology");
    let sources = ["lineage.ttl", "variants.ttl", "vocabulary.ttl"]
        .into_iter()
        .map(|name| {
            let path = paths.join(name);
            Ok(Source {
                document_id: name.to_owned(),
                format: "turtle".into(),
                base_iri: None,
                expected_sha256: format!("{:x}", Sha256::digest(fs::read(&path)?)),
                path,
            })
        })
        .collect::<Result<Vec<_>>>()?;
    Ok(OntologyEngine::build(&sources, "rdfs-supported-v1", &[])?.0)
}

fn local(term: &Value) -> Result<String> {
    ensure!(term["type"] == "uri", "expected a fixture IRI");
    let id = term["value"]
        .as_str()
        .and_then(|s| s.strip_prefix(NS))
        .context("foreign fixture IRI")?;
    ensure!(
        !id.is_empty()
            && id
                .bytes()
                .all(|c| c.is_ascii_alphanumeric() || b"-._".contains(&c)),
        "unsupported fixture name"
    );
    Ok(id.to_owned())
}

struct Lab<'a> {
    engine: &'a OntologyEngine,
    flags: Names,
    fields: Names,
    version: String,
}

#[derive(Default, Serialize, PartialEq, Eq, PartialOrd, Ord)]
struct Node {
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    edges: BTreeMap<String, String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    guard: Option<(String, bool)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    evidence: Option<String>,
    leaf: bool,
}
type Graph = BTreeMap<String, Node>;
type Views = BTreeMap<String, Graph>;

#[derive(Serialize, PartialEq, Eq, PartialOrd, Ord)]
struct Alternative {
    requires: Flags,
    results: Names,
    #[serde(skip_serializing_if = "BTreeMap::is_empty")]
    trace: Views,
}

#[derive(Serialize)]
struct Answer {
    certain: Names,
    possible: Names,
    unknown: Names,
    affects_results: Names,
    alternatives: BTreeSet<Alternative>,
}

impl<'a> Lab<'a> {
    fn new(engine: &'a OntologyEngine) -> Result<Self> {
        let pack = engine.pack();
        let meta = pack.metadata();
        ensure!(
            meta.profile_id == "rdfs-supported-v1" && meta.fixpoint_reached,
            "expected a complete RDFS Pack"
        );
        for key in ["requestValue", "selected"] {
            ensure!(
                pack.term_id(&format!("<{NS}{key}>")).is_none(),
                "reserved overlay predicate {key} already in Pack"
            );
        }
        let registry = |query: &str, column: &str| -> Result<Names> {
            let response: Value = serde_json::from_slice(&engine.query(query, View::Closure)?)?;
            response["results"]["bindings"]
                .as_array()
                .context("invalid registry")?
                .iter()
                .map(|r| local(&r[column]))
                .collect()
        };
        let flags = registry(FLAGS, "flag")?;
        let fields = registry(FIELDS, "field")?;
        ensure!(
            !flags.is_empty() && flags.len() <= 32,
            "expected 1..32 Boolean flags"
        );
        let version = format!(
            "{:x}",
            Sha256::new()
                .chain_update(&meta.semantic_fingerprint)
                .chain_update(include_bytes!("scenario_lab.rs"))
                .chain_update(CHOOSE)
                .chain_update(TRACE)
                .finalize()
        );
        Ok(Self {
            engine,
            flags,
            fields,
            version,
        })
    }

    fn world(&self, flags: &Flags) -> Result<Views> {
        // Names come exclusively from admitted Pack IRIs. Values are typed
        // bools. No request string is interpreted as a SPARQL expression.
        let mut rows = String::new();
        for name in &self.flags {
            rows.push_str(&format!(" (<{NS}{name}> {})", flags[name]));
        }
        let inject = format!(
            "PREFIX x: <{NS}> CONSTRUCT {{ ?flag x:requestValue ?value }} WHERE {{ VALUES (?flag ?value) {{ {rows} }} }}"
        );
        let reply = self.engine.query_with_derived(
            TRACE,
            View::Closure,
            &BTreeMap::new(),
            &BTreeMap::new(),
            &[],
            DerivedOptions {
                queries: &[inject, CHOOSE.to_owned()],
                max_derived_facts: 256,
                max_intermediate_rows: 1024,
            },
        )?;
        let result: Value = serde_json::from_slice(&reply)?;
        let mut views = Views::new();
        for row in result["results"]["bindings"]
            .as_array()
            .context("invalid trace")?
        {
            let view = views.entry(local(&row["view"])?).or_default();
            let name = local(&row["node"])?;
            let node = view.entry(name.clone()).or_default();
            node.leaf = row.get("leaf").is_some();
            if let Some(edge) = row.get("edge") {
                let key = local(edge)?;
                ensure!(
                    node.edges.insert(key, local(&row["next"])?).is_none(),
                    "ambiguous edge on {name}"
                );
            }
            if let Some(guard) = row.get("flag") {
                let key = local(guard)?;
                let val = row["value"]["value"]
                    .as_str()
                    .context("unmodeled guard")?
                    .parse::<bool>()?;
                ensure!(flags.get(&key) == Some(&val), "guard mismatch");
                node.guard = Some((key, val));
            }
            node.evidence = row["evidence"]["value"].as_str().map(str::to_owned);
        }
        ensure!(!views.is_empty(), "no views");
        for graph in views.values() {
            for (name, node) in graph {
                ensure!(
                    node.leaf == node.edges.is_empty()
                        && node.guard.is_some() == node.edges.contains_key("selected")
                        && (node.guard.is_none() || node.edges.len() == 1)
                        && node.edges.values().all(|n| graph.contains_key(n)),
                    "incomplete branch at {name}"
                );
            }
            // A cycle cannot be a complete derivation of a field expression.
            let mut done = BTreeSet::new();
            while done.len() < graph.len() {
                let before = done.len();
                for (name, node) in graph {
                    if node.edges.values().all(|id| done.contains(id)) {
                        done.insert(name);
                    }
                }
                ensure!(done.len() > before, "cyclic expression");
            }
        }
        Ok(views)
    }

    fn evaluate(
        &self,
        sources: Option<&str>,
        impact: Option<&str>,
        context: &Flags,
        trace: bool,
    ) -> Result<Answer> {
        ensure!(
            sources.is_some() != impact.is_some(),
            "choose sources or impact"
        );
        ensure!(
            context.keys().all(|k| self.flags.contains(k)),
            "unknown flag name"
        );
        ensure!(
            impact.is_none_or(|id| self.fields.contains(id)),
            "unknown source field"
        );
        let free: Vec<_> = self
            .flags
            .iter()
            .filter(|k| !context.contains_key(*k))
            .collect();
        ensure!(free.len() <= 8, "at most 256 Boolean completions");
        let mut worlds = vec![];
        let mut relevant = Names::new();
        for mask in 0..(1 << free.len()) {
            let mut flags = context.clone();
            for (i, key) in free.iter().enumerate() {
                flags.insert((*key).clone(), mask & (1 << i) != 0);
            }
            let views = self.world(&flags)?;
            let results: Names = if let Some(view) = sources {
                relevant.insert(view.to_owned());
                views
                    .get(view)
                    .context("unknown view")?
                    .iter()
                    .filter(|(_, node)| node.leaf)
                    .map(|(k, _)| k.clone())
                    .collect()
            } else {
                let target = impact.context("missing impact target")?;
                let views: Names = views
                    .iter()
                    .filter(|(_, graph)| graph.get(target).is_some_and(|n| n.leaf))
                    .map(|(view, _)| view.clone())
                    .collect();
                relevant.extend(views.iter().cloned());
                views
            };
            worlds.push((results, views));
        }
        // Distinguish an unknown guard on a path from one that can change
        // the requested answer. Flip just that bit in every completion.
        let mut affects_results = Names::new();
        for (i, key) in free.iter().enumerate() {
            if (0..worlds.len()).any(|j| worlds[j].0 != worlds[j ^ (1 << i)].0) {
                affects_results.insert((*key).clone());
            }
        }
        let mut alternatives = BTreeSet::new();
        let mut certain = worlds[0].0.clone();
        let mut possible = Names::new();
        let mut unknown = Names::new();
        for (results, mut views) in worlds {
            certain.retain(|id| results.contains(id));
            possible.extend(results.iter().cloned());
            views.retain(|name, _| relevant.contains(name));
            let requires: Flags = views
                .values()
                .flat_map(|g| g.values())
                .filter_map(|n| n.guard.clone())
                .collect();
            unknown.extend(
                requires
                    .keys()
                    .filter(|k| !context.contains_key(*k))
                    .cloned(),
            );
            alternatives.insert(Alternative {
                requires,
                results,
                trace: if trace { views } else { Views::new() },
            });
        }
        possible.retain(|id| !certain.contains(id));
        Ok(Answer {
            certain,
            possible,
            unknown,
            affects_results,
            alternatives,
        })
    }
}

fn main() -> Result<()> {
    let args = Args::parse();
    let engine = match &args.pack {
        Some(p) => OntologyEngine::load_pack(p)?,
        None => build()?,
    };
    let lab = Lab::new(&engine)?;
    ensure!(
        args.expect.as_ref().is_none_or(|v| v == &lab.version),
        "snapshot or scenario program mismatch"
    );
    let mut answers = vec![];
    if args.compare || args.case.is_some() {
        for c in serde_json::from_str::<Vec<Case>>(include_str!("scenarios/cases.json"))? {
            if args.case.as_ref().is_some_and(|id| id != &c.id) {
                continue;
            }
            let a = lab.evaluate(
                c.sources.as_deref(),
                c.impact.as_deref(),
                &c.context,
                args.trace,
            )?;
            ensure!(
                a.certain == c.certain && a.possible == c.possible,
                "{} differs from frozen expectations",
                c.id
            );
            answers.push(json!({"id":c.id,"answer":a,"inputs":c.context,"sources":c.sources,"impact":c.impact}));
        }
        ensure!(!answers.is_empty(), "unknown case");
    } else {
        let mut flags = Flags::new();
        for arg in args.flag {
            let (k, v) = arg
                .split_once('=')
                .context("expected name=true or name=false")?;
            ensure!(
                flags.insert(k.into(), v.parse()?).is_none(),
                "duplicate flag"
            );
        }
        let a = lab.evaluate(
            args.sources.as_deref(),
            args.impact.as_deref(),
            &flags,
            args.trace,
        )?;
        answers
            .push(json!({"answer":a,"inputs":flags,"sources":args.sources,"impact":args.impact}));
    }
    println!(
        "{}",
        json!({"kind":"static","version":lab.version,"snapshot":engine.pack().metadata().semantic_fingerprint,"answers":answers})
    );
    Ok(())
}

#[cfg(test)]
#[path = "scenarios/tests.rs"]
mod tests;
