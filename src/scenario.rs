//! Finite-domain counterfactuals on the existing request-local Overlay.
//! No evaluation callbacks and no domain-specific predicates or expressions.
use crate::engine::{
    DerivedOptions, OntologyEngine,
    controlled::{self, DerivedRequest, Options, Status},
};
use anyhow::{Context, Result, bail, ensure};
use ontokiln_pack::v4::View;
use ontokiln_reasoner::parameters::{Parameter, ValuesTable};
use oxrdf::Term;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use sha2::{Digest, Sha256};
use std::{
    collections::{BTreeMap, BTreeSet},
    time::Instant,
};

const INJECT: &str = "CONSTRUCT { ?__s ?__p ?__o } WHERE { VALUES (?__s ?__p ?__o) {} }";
type Assignments = BTreeMap<String, String>;
type Bag = BTreeMap<String, usize>;

/// Keys are RDF IRI spellings. Domain members are IRIs or literals.
#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Program {
    pub input_predicate: String,
    pub domains: BTreeMap<String, Vec<String>>,
    #[serde(default)]
    pub derived: Vec<String>,
    pub query: String,
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub program: Program,
    #[serde(default)]
    pub known: Assignments,
    #[serde(default)]
    pub facts: Vec<[String; 3]>,
    pub expect_version: Option<String>,
    #[serde(default)]
    pub trace: bool,
}

#[derive(Clone)]
pub struct Limits {
    pub query: Options,
    pub max_worlds: usize,
    pub max_derived_facts: u64,
    pub max_intermediate_rows: u64,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            query: Options {
                max_rows: Some(100_000),
                ..Default::default()
            },
            max_worlds: 256,
            max_derived_facts: 100_000,
            max_intermediate_rows: 1_000_000,
        }
    }
}

// Parse once as data and insert using the native VALUES binder. Never
// concatenate request values into the query text.
fn term(raw: &str, iri: bool) -> Result<(String, Parameter)> {
    let t = raw.parse::<Term>().context("invalid scenario RDF term")?;
    let p = match &t {
        Term::NamedNode(n) => Parameter::Iri {
            value: n.as_str().into(),
        },
        Term::Literal(l) if !iri => Parameter::Literal {
            value: l.value().into(),
            language: l.language().map(str::to_owned),
            datatype: l
                .language()
                .is_none()
                .then(|| l.datatype().as_str().to_owned()),
        },
        _ => bail!("expected an IRI for subject/predicate, IRI or literal for object"),
    };
    Ok((t.to_string(), p))
}

fn worlds(request: &Request, limit: usize) -> Result<(Vec<Assignments>, Vec<String>)> {
    let domains = &request.program.domains;
    ensure!(
        domains.len() <= 128 && limit > 0,
        "invalid input or world limit"
    );
    ensure!(
        request.known.keys().all(|k| domains.contains_key(k)),
        "undeclared scenario input"
    );
    let mut result = vec![Assignments::new()];
    let mut unknown = Vec::new();
    for (name, values) in domains {
        ensure!(
            term(name, true)?.0 == *name,
            "input keys require canonical IRIs"
        );
        let values = values
            .iter()
            .map(|v| term(v, false).map(|t| t.0))
            .collect::<Result<Vec<_>>>()?;
        let unique: BTreeSet<_> = values.iter().collect();
        ensure!(
            !values.is_empty() && unique.len() == values.len(),
            "empty or duplicate domain for {name}"
        );
        let allowed = if let Some(raw) = request.known.get(name) {
            let known = term(raw, false)?.0;
            ensure!(values.contains(&known), "value outside domain for {name}");
            vec![known]
        } else {
            unknown.push(name.clone());
            values
        };
        ensure!(
            result.len() <= limit.min(4096) / allowed.len(),
            "scenario world limit exceeded"
        );
        let mut next = Vec::new();
        for previous in result {
            for value in &allowed {
                let mut complete = previous.clone();
                complete.insert(name.clone(), value.clone());
                next.push(complete);
            }
        }
        result = next;
    }
    Ok((result, unknown))
}

fn row(s: &str, p: &str, o: &str) -> Result<Vec<Option<Parameter>>> {
    Ok(vec![
        Some(term(s, true)?.1),
        Some(term(p, true)?.1),
        Some(term(o, false)?.1),
    ])
}

fn bag(answer: &Value) -> Result<Bag> {
    let mut counts = Bag::new();
    if let Some(found) = answer["boolean"].as_bool() {
        if found {
            counts.insert("true".to_string(), 1);
        }
    } else {
        for value in answer["results"]["bindings"]
            .as_array()
            .context("missing scenario rows")?
        {
            let mut normalized = value.clone();
            normalized.sort_all_objects();
            *counts
                .entry(serde_json::to_string(&normalized)?)
                .or_default() += 1;
        }
    }
    Ok(counts)
}

fn summarize(worlds: &[Assignments], bags: &[Bag], unknown: &[String]) -> Result<Value> {
    let mut bounds = BTreeMap::new();
    for b in bags {
        for (key, &count) in b {
            let entry = bounds.entry(key).or_insert((0_usize, count, count));
            entry.0 += 1;
            entry.1 = entry.1.min(count);
            entry.2 = entry.2.max(count);
        }
    }
    // Pair only completions that differ on the input being tested.
    // Keep one pair of zero-based alternative indices per row and input.
    let mut affects = Vec::new();
    let mut evidence = BTreeMap::<&str, BTreeMap<&str, [usize; 2]>>::new();
    for name in unknown {
        let mut groups = BTreeMap::new();
        let mut changed = false;
        for (index, (assignment, b)) in worlds.iter().zip(bags).enumerate() {
            let rest: Vec<_> = assignment.iter().filter(|(key, _)| *key != name).collect();
            if let Some(previous) = groups.insert(rest, index) {
                let other = &bags[previous];
                for key in b.keys().chain(other.keys()) {
                    if b.get(key) != other.get(key) {
                        changed = true;
                        evidence
                            .entry(key)
                            .or_default()
                            .entry(name)
                            .or_insert([previous, index]);
                    }
                }
            }
        }
        if changed {
            affects.push(name);
        }
    }
    let mut rows = Vec::new();
    for (key, (seen, min, max)) in bounds {
        let min = if seen == bags.len() { min } else { 0 };
        let witnesses = evidence.remove(key.as_str()).unwrap_or_default();
        rows.push(
            json!({"row":serde_json::from_str::<Value>(key)?, "min":min,"max":max,
            "witnesses":witnesses,"status":if min>0 {"certain"} else {"possible"}}),
        );
    }
    Ok(json!({"rows":rows,"unknown":unknown,"affects_results":affects}))
}

fn charge(limit: &mut Option<u64>, count: u64) -> Result<()> {
    if let Some(left) = limit {
        *left = left
            .checked_sub(count)
            .context("scenario budget exceeded")?;
    }
    Ok(())
}

fn check_time(options: &Options, started: Instant) -> Result<()> {
    ensure!(!options.cancellation.is_cancelled(), "scenario cancelled");
    ensure!(
        options.timeout.is_none_or(|t| started.elapsed() < t),
        "scenario timed out"
    );
    Ok(())
}

/// Every completion must succeed. Additive limits cover the entire request.
/// Buffer occupancy is a peak, so it starts afresh for serial completions.
pub fn evaluate(
    engine: &OntologyEngine,
    request: &Request,
    view: View,
    limits: &Limits,
) -> Result<Value> {
    let started = Instant::now();
    let program = &request.program;
    let meta = engine.pack().metadata();
    let predicate = term(&program.input_predicate, true)?.0;
    ensure!(
        meta.fixpoint_reached && engine.pack().term_id(&predicate).is_none(),
        "incomplete snapshot or reserved predicate collision"
    );
    ensure!(
        program.derived.len() < 32,
        "at most 31 derived queries plus scenario inputs"
    );
    let scope = match view {
        View::Asserted => "asserted",
        View::Inferred => "inferred",
        View::Closure => "closure",
    };
    let digest = |v: &[u8]| format!("{:x}", Sha256::digest(v));
    let version = digest(&serde_json::to_vec(&(
        "ontokiln-scenario/v1",
        meta,
        scope,
        program,
    ))?);
    ensure!(
        request
            .expect_version
            .as_ref()
            .is_none_or(|v| v == &version),
        "scenario version mismatch"
    );
    check_time(&limits.query, started)?;
    let (worlds, unknown) = worlds(request, limits.max_worlds)?;
    let mut fixed = Vec::new();
    for [s, p, o] in &request.facts {
        ensure!(
            term(p, true)?.0 != predicate,
            "temporary facts may not override inputs"
        );
        fixed.push(row(s, p, o)?);
    }
    let mut options = limits.query.clone();
    options.allow_truncation = false;
    let mut facts = limits.max_derived_facts;
    let mut intermediate = limits.max_intermediate_rows;
    let mut queries = program.derived.clone();
    let inject = !fixed.is_empty() || !program.domains.is_empty();
    if inject {
        queries.insert(0, INJECT.to_string());
    }
    let mut alternatives = Vec::new();
    let mut bags = Vec::new();
    let mut measurements = Vec::new();
    for (i, assignment) in worlds.iter().enumerate() {
        check_time(&limits.query, started)?;
        let mut rows = fixed.clone();
        for (key, value) in assignment {
            rows.push(row(key, &predicate, value)?);
        }
        let table = ValuesTable {
            variables: ["__s", "__p", "__o"].map(String::from).into(),
            rows,
        };
        let tables = if inject {
            std::slice::from_ref(&table)
        } else {
            &[]
        };
        options.timeout = limits
            .query
            .timeout
            .map(|t| t.saturating_sub(started.elapsed()));
        let mut overlay = Vec::new();
        let response = controlled::execute_chain(
            engine,
            DerivedRequest {
                query: &program.query,
                view,
                parameters: &Default::default(),
                rdf_bindings: &Default::default(),
                values: tables,
                derived: DerivedOptions {
                    queries: &queries,
                    max_derived_facts: facts,
                    max_intermediate_rows: intermediate,
                },
            },
            &options,
            request.trace.then_some(&mut overlay),
        );
        let report = &response.report.total;
        ensure!(
            report.status == Status::Complete,
            "world {}: {:?} {:?}",
            i + 1,
            report.status,
            report.error
        );
        charge(&mut options.max_rows, report.solution_rows)?;
        charge(&mut options.max_scan_rows, report.scan_rows)?;
        charge(&mut options.max_plan_rows, report.plan_rows)?;
        charge(&mut options.max_path_steps, report.path_steps)?;
        charge(&mut options.max_join_candidates, report.join_candidates)?;
        charge(&mut options.max_sort_comparisons, report.sort_comparisons)?;
        let answer: Value = serde_json::from_slice(&response.answer.context("missing answer")?)?;
        bags.push(bag(&answer)?);
        let mut world = json!({"requires":assignment,"answer":answer});
        let mut offset = 0;
        let mut steps = Vec::new();
        for stage in &response.report.derived_stages {
            facts = facts
                .checked_sub(stage.distinct_facts as u64)
                .context("fact budget")?;
            intermediate = intermediate
                .checked_sub(stage.intermediate_rows)
                .context("intermediate budget")?;
            if request.trace {
                let end = offset + stage.distinct_facts;
                let mut triples = overlay[offset..end]
                    .iter()
                    .map(|t| t.each_ref().map(ToString::to_string))
                    .collect::<Vec<_>>();
                triples.sort();
                steps.push(json!({"stage":stage.index,"source":if inject && stage.index==1 {"inputs"}else{"derived"},
                              "query_sha256":digest(queries[stage.index-1].as_bytes()),"facts":triples}));
                offset = end;
            }
        }
        if request.trace {
            world["overlay"] = json!(steps);
        }
        alternatives.push(world);
        if options.analyze {
            measurements.push(response.report);
        }
    }
    let mut summary = summarize(&worlds, &bags, &unknown)?;
    if alternatives[0]["answer"]["boolean"].is_boolean() {
        let n = bags.iter().filter(|b| !b.is_empty()).count();
        summary["ask"] = json!(if n == 0 {
            "certain_false"
        } else if n == bags.len() {
            "certain_true"
        } else {
            "unknown"
        });
    }
    check_time(&limits.query, started)?;
    let mut result = json!({"format":"ontokiln-scenario/v1","version":version,"view":scope,
        "semantic_fingerprint":meta.semantic_fingerprint,
        "request_sha256":digest(&serde_json::to_vec(&(&version,&request.known,&request.facts,request.trace))?),
        "summary":summary,"alternatives":alternatives});
    if options.analyze {
        result["metrics"] = json!(measurements);
    }
    Ok(result)
}

/// Re-run the pinned request, checking its results and any recorded stages.
/// Timings and execution metrics are observations, not evidence.
pub fn verify(
    engine: &OntologyEngine,
    request: &Request,
    view: View,
    limits: &Limits,
    previous: &Value,
) -> Result<()> {
    let mut actual = evaluate(engine, request, view, limits)?;
    let mut saved = previous.clone();
    for report in [&mut actual, &mut saved] {
        report
            .as_object_mut()
            .context("invalid scenario report")?
            .remove("metrics");
    }
    ensure!(actual == saved, "scenario replay mismatch");
    Ok(())
}
