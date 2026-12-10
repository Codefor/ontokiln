//! In-memory positive-rule fixpoint over physical RDF quads.
//!
//! The rule representation and built-in RDFS rules follow Full's admitted
//! ontology-rule-ir/v1 profile, but runtime relationships remain integer IDs.
//! These rules operate on the physical default graph unless an atom explicitly
//! declares a graph. The SPARQL default-graph union is NOT a rule input scope.
use crate::v4::{CompiledSources, source_statements, term_kind};
use anyhow::{Context, Result, bail, ensure};
use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4, Quad, Statement};
use oxrdf::Term;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Filter {
    pub op: String,
    pub var: String,
}

#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Rule {
    pub rule_id: String,
    pub head: Vec<String>,
    pub body: Vec<Vec<String>>,
    #[serde(default)]
    pub filters: Vec<Filter>,
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Materialization {
    pub explicit_facts: usize,
    pub inferred_facts: usize,
    pub fixpoint_iterations: usize,
    pub executed_rule_evaluations: usize,
}

#[path = "v4_materialize/binding.rs"]
mod binding;
use binding::{Cell, bind_atom, resolve, undo};
#[path = "v4_materialize/bucket_key.rs"]
mod bucket_key;
#[path = "v4_materialize/candidates.rs"]
mod candidates;
use candidates::Candidates;

#[derive(Clone, Copy)]
enum Check {
    Iri,
    Resource,
    Literal,
}

struct Program {
    head: [Cell; 4],
    body: Vec<[Cell; 4]>,
    filters: Vec<(Check, usize)>,
    variables: usize,
}

#[derive(Default)]
struct Relation {
    rows: Vec<Quad>,
    by_p: HashMap<u32, Vec<usize>>,
    by_s: HashMap<u32, Vec<usize>>,
    by_sp: HashMap<(u32, u32), Vec<usize>>,
    by_po: HashMap<(u32, u32), Vec<usize>>,
}
impl Relation {
    fn insert(&mut self, q: Quad) {
        let row = self.rows.len();
        self.rows.push(q);
        let keys = bucket_key::for_row(q);
        self.by_p.entry(keys.predicate).or_default().push(row);
        self.by_s.entry(keys.subject).or_default().push(row);
        self.by_sp
            .entry(keys.subject_predicate)
            .or_default()
            .push(row);
        self.by_po
            .entry(keys.predicate_object)
            .or_default()
            .push(row);
    }
    fn candidates(&self, pattern: [Option<u32>; 4]) -> impl Iterator<Item = &Quad> {
        let [_, s, p, o] = pattern;
        use bucket_key::Key;
        let selected = match bucket_key::choose(s, p, o) {
            Key::All => None,
            Key::Predicate(p) => Some(self.by_p.get(&p).map_or(&[][..], Vec::as_slice)),
            Key::Subject(s) => Some(self.by_s.get(&s).map_or(&[][..], Vec::as_slice)),
            Key::SubjectPredicate(s, p) => {
                Some(self.by_sp.get(&(s, p)).map_or(&[][..], Vec::as_slice))
            }
            Key::PredicateObject(p, o) => {
                Some(self.by_po.get(&(p, o)).map_or(&[][..], Vec::as_slice))
            }
        };
        Candidates::new(&self.rows, selected)
    }
}
fn var(s: &str) -> bool {
    s.starts_with('?')
        && s.len() > 1
        && s[1..]
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || c == b'_')
}
fn atom(values: &[String]) -> Result<[String; 4]> {
    ensure!(
        values.len() == 3 || values.len() == 4,
        "RULE_INVALID: atoms need 3 or 4 terms"
    );
    let cells: Vec<_> = if values.len() == 3 {
        std::iter::once("DEFAULT".to_owned())
            .chain(values.iter().cloned())
            .collect()
    } else {
        values.to_vec()
    };
    let mut canonical = Vec::with_capacity(4);
    for (column, value) in cells.iter().enumerate() {
        if value == "DEFAULT" {
            ensure!(column == 0, "RULE_INVALID: DEFAULT only in graph position");
            canonical.push(value.clone());
        } else if var(value) {
            canonical.push(value.clone());
        } else {
            ensure!(!value.starts_with('?'), "RULE_INVALID: invalid variable");
            let parsed = value
                .parse::<Term>()
                .context("RULE_INVALID: invalid RDF term")?;
            ensure!(
                !(column == 0 || column == 1) || !matches!(parsed, Term::Literal(_)),
                "RULE_INVALID: subject/graph cannot be a literal"
            );
            ensure!(
                column != 2 || matches!(parsed, Term::NamedNode(_)),
                "RULE_INVALID: predicate must be an IRI"
            );
            canonical.push(parsed.to_string());
        }
    }
    Ok(canonical.try_into().expect("exactly four cells"))
}

fn normalize_rules(rules: &[Rule]) -> Result<Vec<Rule>> {
    let mut ids = HashSet::new();
    let mut result = Vec::with_capacity(rules.len());
    for rule in rules {
        ensure!(
            !rule.rule_id.is_empty() && ids.insert(rule.rule_id.as_str()),
            "RULE_INVALID: duplicate or empty rule id"
        );
        ensure!(
            !rule.body.is_empty() && rule.body.len() <= 16,
            "RULE_INVALID: rule requires 1..16 atoms"
        );
        let body = rule
            .body
            .iter()
            .map(|a| atom(a).map(|a| a.to_vec()))
            .collect::<Result<Vec<_>>>()?;
        let head = atom(&rule.head)?.to_vec();
        let bound: HashSet<_> = body.iter().flatten().filter(|v| var(v)).collect();
        for h in head.iter().filter(|v| var(v)) {
            ensure!(bound.contains(h), "UNSAFE_RULE: unbound head variable {h}");
        }
        for f in &rule.filters {
            ensure!(
                bound.contains(&f.var),
                "UNSUPPORTED_RULE_PROFILE: unbound filter variable"
            );
            ensure!(
                ["isIRI", "isResource", "isLiteral"].contains(&f.op.as_str()),
                "UNSUPPORTED_RULE_PROFILE: unsupported term-kind filter"
            );
        }
        result.push(Rule {
            rule_id: rule.rule_id.clone(),
            head,
            body,
            filters: rule.filters.clone(),
        });
    }
    Ok(result)
}

fn compile_rules(rules: &[Rule], terms: &HashMap<&str, u32>) -> Result<Vec<Program>> {
    let mut output = Vec::new();
    for rule in rules {
        let mut vars = HashMap::<String, usize>::new();
        for term in rule.body.iter().flatten().filter(|v| var(v)) {
            let next = vars.len();
            vars.entry(term.clone()).or_insert(next);
        }
        let encode = |cells: &[String]| -> Result<[Cell; 4]> {
            cells
                .iter()
                .map(|value| {
                    if var(value) {
                        Ok(Cell::Var(
                            *vars.get(value).context("UNSAFE_RULE: unbound variable")?,
                        ))
                    } else if value == "DEFAULT" {
                        Ok(Cell::Fixed(DEFAULT_GRAPH))
                    } else {
                        Ok(Cell::Fixed(
                            *terms
                                .get(value.as_str())
                                .context("missing normalized rule term")?,
                        ))
                    }
                })
                .collect::<Result<Vec<_>>>()?
                .try_into()
                .map_err(|_| anyhow::anyhow!("invalid atom"))
        };
        let filters = rule
            .filters
            .iter()
            .map(|f| {
                Ok((
                    match f.op.as_str() {
                        "isIRI" => Check::Iri,
                        "isResource" => Check::Resource,
                        "isLiteral" => Check::Literal,
                        _ => bail!("unsupported filter"),
                    },
                    *vars.get(&f.var).context("missing filter variable")?,
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        output.push(Program {
            head: encode(&rule.head)?,
            body: rule
                .body
                .iter()
                .map(|a| encode(a))
                .collect::<Result<Vec<_>>>()?,
            filters,
            variables: vars.len(),
        });
    }
    Ok(output)
}

struct Evaluation<'a> {
    all: &'a Relation,
    delta: &'a Relation,
    kind: &'a [u8],
}

fn evaluate(
    rule: &Program,
    index: usize,
    pivot: usize,
    env: &mut [Option<u32>],
    context: &Evaluation<'_>,
    output: &mut HashSet<Quad>,
) -> Result<()> {
    if index == rule.body.len() {
        for (check, variable) in &rule.filters {
            let id = env[*variable].context("unbound term-kind filter")?;
            let tag = context.kind.get(id as usize).copied().unwrap_or(b'D');
            if !match check {
                Check::Iri => tag == b'I',
                Check::Resource => tag == b'I' || tag == b'B',
                Check::Literal => tag == b'L',
            } {
                return Ok(());
            }
        }
        let result: Quad = rule
            .head
            .map(|cell| resolve(cell, env).expect("safe head variables were bound by the body"));
        ensure!(
            result[1] != DEFAULT_GRAPH && result[2] != DEFAULT_GRAPH && result[3] != DEFAULT_GRAPH,
            "RULE_INVALID: DEFAULT only in graph position"
        );
        let term_kind = |id: u32| context.kind.get(id as usize).copied().unwrap_or(b'D');
        ensure!(
            term_kind(result[1]) != b'L'
                && term_kind(result[2]) == b'I'
                && (result[0] == DEFAULT_GRAPH || term_kind(result[0]) != b'L'),
            "RULE_INVALID: derived quad has invalid RDF term kinds"
        );
        output.insert(result);
        return Ok(());
    }
    let atom = &rule.body[index];
    let bound = atom.map(|cell| resolve(cell, env));
    let relation = if index == pivot {
        context.delta
    } else {
        context.all
    };
    for &quad in relation.candidates(bound) {
        let (compatible, trail) = bind_atom(atom, quad, env);
        if compatible {
            evaluate(rule, index + 1, pivot, env, context, output)?;
        }
        undo(trail, env);
    }
    Ok(())
}

fn build(id: &str, head: &[&str], body: &[&[&str]], filters: &[(&str, &str)]) -> Rule {
    Rule {
        rule_id: format!("rdfs-v1:{id}"),
        head: head.iter().map(|x| (*x).into()).collect(),
        body: body
            .iter()
            .map(|row| row.iter().map(|x| (*x).into()).collect())
            .collect(),
        filters: filters
            .iter()
            .map(|(op, var)| Filter {
                op: (*op).into(),
                var: (*var).into(),
            })
            .collect(),
    }
}

/// Exactly the six RDFS rule templates and three inverse/symmetric templates
/// already used by Full. Property-chain RDF list extraction is a separate step.
pub fn profile_rules(profile: &str) -> Result<Vec<Rule>> {
    ensure!(
        [
            "no-rules-v1",
            "datalog-v1",
            "rdfs-supported-v1",
            "rdfs-property-chain-v1"
        ]
        .contains(&profile),
        "UNSUPPORTED_RULE_PROFILE: unknown profile"
    );
    if !profile.starts_with("rdfs-") {
        return Ok(vec![]);
    }
    let rdf = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>";
    let sc = "<http://www.w3.org/2000/01/rdf-schema#subClassOf>";
    let sp = "<http://www.w3.org/2000/01/rdf-schema#subPropertyOf>";
    let domain = "<http://www.w3.org/2000/01/rdf-schema#domain>";
    let range = "<http://www.w3.org/2000/01/rdf-schema#range>";
    let mut rules = vec![
        build(
            "subclass-transitive",
            &["?a", sc, "?c"],
            &[&["?a", sc, "?b"], &["?b", sc, "?c"]],
            &[],
        ),
        build(
            "type",
            &["?x", rdf, "?b"],
            &[&["?x", rdf, "?a"], &["?a", sc, "?b"]],
            &[],
        ),
        build(
            "subproperty-transitive",
            &["?a", sp, "?c"],
            &[&["?a", sp, "?b"], &["?b", sp, "?c"]],
            &[],
        ),
        build(
            "property",
            &["?x", "?q", "?y"],
            &[&["?p", sp, "?q"], &["?x", "?p", "?y"]],
            &[],
        ),
        build(
            "domain",
            &["?x", rdf, "?c"],
            &[&["?p", domain, "?c"], &["?x", "?p", "?y"]],
            &[],
        ),
        build(
            "range",
            &["?y", rdf, "?c"],
            &[&["?p", range, "?c"], &["?x", "?p", "?y"]],
            &[("isResource", "?y")],
        ),
    ];
    if profile == "rdfs-property-chain-v1" {
        let inv = "<http://www.w3.org/2002/07/owl#inverseOf>";
        let symmetric = "<http://www.w3.org/2002/07/owl#SymmetricProperty>";
        rules.extend([
            build(
                "inverse-forward",
                &["?y", "?q", "?x"],
                &[&["?p", inv, "?q"], &["?x", "?p", "?y"]],
                &[("isIRI", "?p"), ("isIRI", "?q"), ("isResource", "?y")],
            ),
            build(
                "inverse-reverse",
                &["?y", "?p", "?x"],
                &[&["?p", inv, "?q"], &["?x", "?q", "?y"]],
                &[("isIRI", "?p"), ("isIRI", "?q"), ("isResource", "?y")],
            ),
            build(
                "symmetric",
                &["?y", "?p", "?x"],
                &[&["?p", rdf, symmetric], &["?x", "?p", "?y"]],
                &[("isResource", "?y")],
            ),
        ]);
    }
    Ok(rules)
}

/// Extract executable OWL propertyChainAxiom lists using the same scope and
/// inverse-property guards as the prior Full compiler. Lists are read from
/// asserted quads; only the physical default graph is eligible.
fn property_chain_rules(terms: &[String], quads: &[Quad]) -> Result<Vec<Rule>> {
    let term_id = |text: &str| {
        terms
            .binary_search_by(|word| word.as_str().cmp(text))
            .ok()
            .map(|id| id as u32)
    };
    let term = |id: u32| terms.get(id as usize).map(String::as_str);
    let chain_iri = "<http://www.w3.org/2002/07/owl#propertyChainAxiom>";
    let Some(chain_id) = term_id(chain_iri) else {
        return Ok(vec![]);
    };
    let nil = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#nil>";
    let first = term_id("<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>");
    let rest = term_id("<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>");
    let inverse = term_id("<http://www.w3.org/2002/07/owl#inverseOf>");
    let predicates: HashSet<_> = [Some(chain_id), first, rest, inverse]
        .into_iter()
        .flatten()
        .collect();
    let facts: BTreeSet<_> = quads
        .iter()
        .filter(|quad| predicates.contains(&quad[2]))
        .copied()
        .collect();
    let single = |subject: u32, predicate: Option<u32>| -> Result<u32> {
        let predicate = predicate.context("RULE_INVALID: missing RDF list predicate")?;
        let values: Vec<u32> = facts
            .range(
                [DEFAULT_GRAPH, subject, predicate, 0]
                    ..=[DEFAULT_GRAPH, subject, predicate, u32::MAX],
            )
            .take(2)
            .map(|quad| quad[3])
            .collect();
        ensure!(
            values.len() == 1,
            "RULE_INVALID: property chain requires exactly one asserted RDF list edge"
        );
        Ok(values[0])
    };
    let mut generated = BTreeMap::new();
    for quad in facts.iter().filter(|quad| quad[2] == chain_id) {
        ensure!(
            quad[0] == DEFAULT_GRAPH,
            "UNSUPPORTED_RULE_PROFILE: property chains require the physical default graph"
        );
        let predicate = term(quad[1]).context("invalid property-chain predicate ID")?;
        ensure!(
            predicate.starts_with('<'),
            "RULE_INVALID: property-chain subject must be a named property"
        );
        let mut cursor = quad[3];
        let mut seen = HashSet::new();
        let mut chain = Vec::<(String, bool)>::new();
        while term(cursor) != Some(nil) {
            ensure!(
                term(cursor).is_some_and(|term| term.starts_with("_:"))
                    && seen.insert(cursor)
                    && chain.len() < 16,
                "RULE_INVALID: property-chain RDF list is cyclic or oversized"
            );
            let item = single(cursor, first)?;
            let successor = single(cursor, rest)?;
            let member = term(item).context("invalid property-chain member ID")?;
            let (property, reversed) = if member.starts_with('<') {
                (member.to_owned(), false)
            } else if member.starts_with("_:") {
                let target=single(item,inverse).map_err(|_| anyhow::anyhow!(
                    "UNSUPPORTED_RULE_PROFILE: inverse property-chain member needs one inverseOf"))?;
                let property = term(target).context("inverse property target ID")?;
                ensure!(
                    property.starts_with('<'),
                    "UNSUPPORTED_RULE_PROFILE: inverse property-chain member must name a property"
                );
                (property.to_owned(), true)
            } else {
                bail!("UNSUPPORTED_RULE_PROFILE: chain member must be a named property or inverse");
            };
            chain.push((property, reversed));
            cursor = successor;
        }
        ensure!(!chain.is_empty(), "RULE_INVALID: empty property chain");
        let body: Vec<Vec<String>> = chain
            .iter()
            .enumerate()
            .map(|(i, (property, reversed))| {
                let (s, o) = if *reversed { (i + 1, i) } else { (i, i + 1) };
                vec![format!("?v{s}"), property.clone(), format!("?v{o}")]
            })
            .collect();
        let filters = chain
            .iter()
            .enumerate()
            .filter(|(_, (_, reversed))| *reversed)
            .map(|(i, _)| Filter {
                op: "isResource".into(),
                var: format!("?v{i}"),
            })
            .collect();
        let rule_id = format!(
            "owl-chain:{:x}",
            Sha256::digest(serde_json::to_vec(&(predicate.to_owned(), chain))?)
        );
        generated.insert(
            rule_id.clone(),
            Rule {
                rule_id,
                head: vec![
                    "?v0".into(),
                    predicate.to_owned(),
                    format!("?v{}", body.len()),
                ],
                body,
                filters,
            },
        );
    }
    Ok(generated.into_values().collect())
}

/// Compute a complete, immutable closure without an SQLite file or external
/// process. A failed rule or incomplete fixpoint publishes no Pack.
pub fn materialize(
    pack: PackV4,
    profile: &str,
    user_rules: &[Rule],
) -> Result<(PackV4, Materialization)> {
    profile_rules(profile)?;
    ensure!(
        profile != "no-rules-v1" || user_rules.is_empty(),
        "UNSUPPORTED_RULE_PROFILE: no-rules does not accept rules"
    );
    ensure!(
        (0..pack.quad_count()).all(|row| pack.is_asserted(row)),
        "Pack v4 materialization requires asserted-only input"
    );
    if profile == "no-rules-v1"
        && pack.metadata().profile_id == "no-rules-v1"
        && pack.metadata().fixpoint_reached
    {
        let stats = Materialization {
            explicit_facts: pack.quad_count(),
            ..Materialization::default()
        };
        return Ok((pack, stats));
    }
    let kind = pack
        .terms()
        .iter()
        .map(|text| text.parse::<Term>().map(|term| term_kind(&term)))
        .collect::<std::result::Result<Vec<_>, _>>()?;
    let mut quads = Vec::with_capacity(pack.quad_count());
    let mut source_offsets = Vec::with_capacity(pack.quad_count() + 1);
    let mut source_ids = Vec::new();
    source_offsets.push(0);
    for row in 0..pack.quad_count() {
        quads.push(pack.quad(row).expect("validated Pack row"));
        source_ids.extend_from_slice(pack.sources(row).expect("validated Pack provenance"));
        source_offsets.push(source_ids.len() as u64);
    }
    let input = CompiledSources {
        terms: pack.terms().to_vec(),
        quads,
        source_offsets,
        source_ids,
        metadata: pack.metadata().clone(),
        kind,
    };
    drop(pack);
    materialize_compiled(input, profile, user_rules)
}

pub(crate) fn materialize_compiled(
    mut input: CompiledSources,
    profile: &str,
    user_rules: &[Rule],
) -> Result<(PackV4, Materialization)> {
    let mut rules = profile_rules(profile)?;
    ensure!(
        profile != "no-rules-v1" || user_rules.is_empty(),
        "UNSUPPORTED_RULE_PROFILE: no-rules does not accept rules"
    );
    if profile == "no-rules-v1" {
        if input.metadata.profile_id != profile || !input.metadata.fixpoint_reached {
            input.metadata.profile_id = profile.into();
            input.metadata.fixpoint_reached = true;
            let recipe = serde_json::to_vec(&(profile, &rules))?;
            input.metadata.semantic_fingerprint = format!(
                "{:x}",
                Sha256::digest([input.metadata.source_tree_digest.as_bytes(), &recipe].concat())
            );
        }
        let pack = input.into_pack()?;
        let stats = Materialization {
            explicit_facts: pack.quad_count(),
            ..Materialization::default()
        };
        return Ok((pack, stats));
    }
    if profile == "rdfs-property-chain-v1" {
        rules.extend(property_chain_rules(&input.terms, &input.quads)?);
    }
    rules.extend(user_rules.iter().cloned());
    let rules = normalize_rules(&rules)?;
    let mut constants = BTreeSet::new();
    for rule in &rules {
        for constant in rule.head.iter().chain(rule.body.iter().flatten()) {
            if constant != "DEFAULT"
                && !var(constant)
                && input.terms.binary_search(constant).is_err()
            {
                constants.insert(constant.clone());
            }
        }
    }
    ensure!(
        input
            .terms
            .len()
            .checked_add(constants.len())
            .is_some_and(|len| len < u32::MAX as usize),
        "Pack v4 term ID space exhausted"
    );
    let mut quads = input.quads;
    let (vocabulary, kind) = if constants.is_empty() {
        (input.terms, input.kind)
    } else {
        let mut mapping = vec![0; input.terms.len()];
        let mut words = Vec::with_capacity(input.terms.len() + constants.len());
        let mut kinds = Vec::with_capacity(words.capacity());
        let mut constants = constants.into_iter().peekable();
        for (old, word) in input.terms.into_iter().enumerate() {
            while constants.peek().is_some_and(|constant| constant < &word) {
                let constant = constants.next().expect("peeked constant");
                kinds.push(term_kind(&constant.parse::<Term>()?));
                words.push(constant);
            }
            mapping[old] = words.len() as u32;
            words.push(word);
            kinds.push(input.kind[old]);
        }
        for constant in constants {
            kinds.push(term_kind(&constant.parse::<Term>()?));
            words.push(constant);
        }
        for quad in &mut quads {
            *quad = crate::v4::term_remap::remap_quad(*quad, &mapping, DEFAULT_GRAPH);
        }
        (words, kinds)
    };
    let dictionary: HashMap<_, _> = vocabulary
        .iter()
        .enumerate()
        .map(|(id, term)| (term.as_str(), id as u32))
        .collect();
    let program = compile_rules(&rules, &dictionary)?;
    let mut all = Relation::default();
    let mut known = HashSet::<Quad>::with_capacity(quads.len());
    for &quad in &quads {
        if known.insert(quad) {
            all.insert(quad);
        }
    }
    let mut delta = None;
    let mut stats = Materialization {
        explicit_facts: known.len(),
        ..Materialization::default()
    };
    let mut inferred = Vec::new();
    if !program.is_empty() {
        loop {
            stats.fixpoint_iterations += 1;
            let mut next = HashSet::new();
            for rule in &program {
                for pivot in 0..rule.body.len() {
                    stats.executed_rule_evaluations += 1;
                    let context = Evaluation {
                        all: &all,
                        delta: delta.as_ref().unwrap_or(&all),
                        kind: &kind,
                    };
                    evaluate(
                        rule,
                        0,
                        pivot,
                        &mut vec![None; rule.variables],
                        &context,
                        &mut next,
                    )?;
                }
            }
            let mut new: Vec<_> = next.into_iter().filter(|q| !known.contains(q)).collect();
            if new.is_empty() {
                break;
            }
            new.sort_unstable();
            let mut upcoming = Relation::default();
            for q in new {
                known.insert(q);
                all.insert(q);
                upcoming.insert(q);
                inferred.push(q);
                stats.inferred_facts += 1;
            }
            delta = Some(upcoming);
        }
    }
    drop((all, delta, known, program, kind, dictionary));
    let mut rows = source_statements(quads, input.source_offsets, input.source_ids);
    rows.reserve_exact(inferred.len());
    rows.extend(inferred.into_iter().map(|quad| Statement {
        quad,
        asserted: false,
        sources: vec![],
    }));
    let mut metadata = input.metadata;
    metadata.profile_id = profile.into();
    metadata.fixpoint_reached = true;
    let recipe = serde_json::to_vec(&(profile, &rules))?;
    metadata.semantic_fingerprint = format!(
        "{:x}",
        Sha256::digest([metadata.source_tree_digest.as_bytes(), &recipe].concat())
    );
    Ok((PackV4::from_statements(vocabulary, rows, metadata)?, stats))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ontokiln_pack::v4::{Document, Metadata, Statement, View};

    #[test]
    fn actual_bucket_wiring_never_discards_a_full_scan_match() {
        let quads = [
            [DEFAULT_GRAPH, 1, 2, 3],
            [4, 1, 2, 4],
            [4, 3, 2, 4],
            [DEFAULT_GRAPH, 1, 4, 3],
            [4, 3, 4, 2],
        ];
        let mut relation = Relation::default();
        for quad in quads {
            relation.insert(quad);
        }
        let choices = [
            None,
            Some(1),
            Some(2),
            Some(3),
            Some(4),
            Some(DEFAULT_GRAPH),
        ];
        for g in choices {
            for s in choices {
                for p in choices {
                    for o in choices {
                        let pattern = [g, s, p, o];
                        let eligible = |q: &&Quad| {
                            pattern
                                .iter()
                                .zip(q.iter())
                                .all(|(want, got)| want.is_none_or(|id| id == *got))
                        };
                        let expected: Vec<_> = quads.iter().filter(eligible).collect();
                        let actual: Vec<_> =
                            relation.candidates(pattern).filter(eligible).collect();
                        assert_eq!(actual, expected, "pattern {pattern:?}");
                    }
                }
            }
        }
    }

    fn fixture(facts: &[(&str, &str, &str)], graph: bool) -> PackV4 {
        let mut vocab = BTreeSet::new();
        for &(s, p, o) in facts {
            vocab.extend([s.to_owned(), p.to_owned(), o.to_owned()]);
        }
        if graph {
            vocab.insert("<urn:g>".into());
        }
        let words: Vec<_> = vocab.into_iter().collect();
        let ids: HashMap<_, _> = words
            .iter()
            .enumerate()
            .map(|(i, t)| (t.clone(), i as u32))
            .collect();
        let rows = facts
            .iter()
            .map(|(s, p, o)| Statement {
                quad: [
                    if graph { ids["<urn:g>"] } else { DEFAULT_GRAPH },
                    ids[*s],
                    ids[*p],
                    ids[*o],
                ],
                asserted: true,
                sources: vec![],
            })
            .collect();
        PackV4::from_statements(words, rows, Metadata::new("no-rules-v1", true)).unwrap()
    }
    #[test]
    fn no_rules_returns_already_indexed_pack_without_rebuilding() {
        let original = fixture(
            &[
                ("<urn:alice>", "<urn:knows>", "<urn:bob>"),
                ("<urn:bob>", "<urn:knows>", "<urn:alice>"),
            ],
            false,
        );
        let root = tempfile::tempdir().unwrap();
        let before = root.path().join("before.pack");
        original.save(&before).unwrap();
        let (after, stats) = materialize(original, "no-rules-v1", &[]).unwrap();
        assert_eq!(stats.explicit_facts, 2);
        assert_eq!(stats.inferred_facts, 0);
        assert_eq!(stats.fixpoint_iterations, 0);
        let completed = root.path().join("after.pack");
        after.save(&completed).unwrap();
        assert_eq!(
            std::fs::read(before).unwrap(),
            std::fs::read(completed).unwrap()
        );
    }

    #[test]
    fn existing_rule_constants_keep_the_pack_term_ids() {
        let input = fixture(
            &[
                ("<urn:a>", "<urn:edge>", "<urn:b>"),
                ("<urn:a>", "<urn:reach>", "<urn:b>"),
            ],
            false,
        );
        let terms = input.terms().to_vec();
        let statements = input.statements().collect::<Vec<_>>();
        let rule = Rule {
            rule_id: "seed".into(),
            head: vec!["?s".into(), "<urn:reach>".into(), "?o".into()],
            body: vec![vec!["?s".into(), "<urn:edge>".into(), "?o".into()]],
            filters: vec![],
        };
        let (pack, stats) = materialize(input, "datalog-v1", &[rule]).unwrap();
        assert_eq!(pack.terms(), terms);
        assert_eq!(pack.statements().collect::<Vec<_>>(), statements);
        assert_eq!(stats.explicit_facts, 2);
        assert_eq!(stats.inferred_facts, 0);
        assert_eq!(stats.fixpoint_iterations, 1);
        assert_eq!(stats.executed_rule_evaluations, 1);
    }

    #[test]
    fn new_rule_constants_remap_named_graphs_and_keep_asserting_sources() {
        let original = fixture(&[("_:item", "<urn:z>", "\"text\"")], true);
        let mut metadata = original.metadata().clone();
        metadata.documents = vec![Document {
            document_id: "source.ttl".into(),
            sha256: "0".repeat(64),
            format: "turtle".into(),
            base_iri: None,
        }];
        let terms = original.terms().to_vec();
        let statements = original
            .statements()
            .map(|mut statement| {
                statement.sources = vec![0];
                statement
            })
            .collect::<Vec<_>>();
        let input =
            PackV4::from_statements(terms.clone(), statements.clone(), metadata.clone()).unwrap();
        let old_graph_id = input.term_id("<urn:g>").unwrap();
        let rule = Rule {
            rule_id: "named-seed".into(),
            head: vec!["?g".into(), "?s".into(), "<urn:a>".into(), "?o".into()],
            body: vec![vec![
                "?g".into(),
                "?s".into(),
                "<urn:z>".into(),
                "?o".into(),
            ]],
            filters: vec![],
        };
        let (pack, stats) = materialize(input, "datalog-v1", std::slice::from_ref(&rule)).unwrap();
        assert_eq!(stats.explicit_facts, 1);
        assert_eq!(stats.inferred_facts, 1);
        assert_eq!(stats.fixpoint_iterations, 2);
        assert_eq!(pack.metadata().documents, metadata.documents);
        let graph_id = pack.term_id("<urn:g>").unwrap();
        assert!(graph_id > old_graph_id);
        let subject = pack.term_id("_:item").unwrap();
        let object = pack.term_id("\"text\"").unwrap();
        let asserted = pack
            .matching(
                Some(subject),
                pack.term_id("<urn:z>"),
                Some(object),
                Some(graph_id),
                View::Asserted,
            )
            .collect::<Vec<_>>();
        assert_eq!(asserted.len(), 1);
        assert_eq!(pack.sources(asserted[0].0), Some([0].as_slice()));
        let derived = pack
            .matching(
                Some(subject),
                pack.term_id("<urn:a>"),
                Some(object),
                Some(graph_id),
                View::Inferred,
            )
            .collect::<Vec<_>>();
        assert_eq!(derived.len(), 1);
        assert_eq!(pack.sources(derived[0].0), Some([].as_slice()));

        let second_input = PackV4::from_statements(terms, statements, metadata).unwrap();
        let (second, second_stats) = materialize(second_input, "datalog-v1", &[rule]).unwrap();
        assert_eq!(stats, second_stats);
        let directory = tempfile::tempdir().unwrap();
        let first_path = directory.path().join("first.pack");
        let second_path = directory.path().join("second.pack");
        pack.save(&first_path).unwrap();
        second.save(&second_path).unwrap();
        assert_eq!(
            std::fs::read(first_path).unwrap(),
            std::fs::read(second_path).unwrap()
        );
    }

    #[test]
    fn datalog_recursive_joins_reach_fixpoint_and_preserve_asserted() {
        let input = fixture(
            &[
                ("<urn:a>", "<urn:edge>", "<urn:b>"),
                ("<urn:b>", "<urn:edge>", "<urn:c>"),
                ("<urn:c>", "<urn:edge>", "<urn:a>"),
            ],
            false,
        );
        let rules = vec![
            Rule {
                rule_id: "seed".into(),
                head: vec!["?x".into(), "<urn:reach>".into(), "?y".into()],
                body: vec![vec!["?x".into(), "<urn:edge>".into(), "?y".into()]],
                filters: vec![],
            },
            Rule {
                rule_id: "transitive".into(),
                head: vec!["?x".into(), "<urn:reach>".into(), "?z".into()],
                body: vec![
                    vec!["?x".into(), "<urn:reach>".into(), "?y".into()],
                    vec!["?y".into(), "<urn:edge>".into(), "?z".into()],
                ],
                filters: vec![],
            },
        ];
        let (pack, stats) = materialize(input, "datalog-v1", &rules).unwrap();
        assert_eq!(stats.explicit_facts, 3);
        assert_eq!(stats.inferred_facts, 9);
        assert!(stats.fixpoint_iterations > 1);
        let p = pack.term_id("<urn:reach>").unwrap();
        assert_eq!(
            pack.union_triples(None, Some(p), None, View::Closure)
                .count(),
            9
        );
        assert_eq!(
            pack.union_triples(None, Some(p), None, View::Asserted)
                .count(),
            0
        );
        assert_eq!(
            pack.union_triples(None, Some(p), None, View::Inferred)
                .count(),
            9
        );
    }

    #[test]
    fn recursive_named_graph_closure_preserves_all_asserting_sources() {
        let original = fixture(
            &[
                ("<urn:a>", "<urn:edge>", "<urn:b>"),
                ("<urn:b>", "<urn:edge>", "<urn:c>"),
            ],
            true,
        );
        let mut metadata = original.metadata().clone();
        metadata.documents = ["first.nt", "second.nt"]
            .map(|name| Document {
                document_id: name.into(),
                sha256: "0".repeat(64),
                format: "ntriples".into(),
                base_iri: None,
            })
            .to_vec();
        let named = original.statements().map(|mut statement| {
            statement.sources = vec![1];
            statement
        });
        let default = original.statements().map(|mut statement| {
            statement.quad[0] = DEFAULT_GRAPH;
            statement.sources = vec![0, 1];
            statement
        });
        let input = PackV4::from_statements(
            original.terms().to_vec(),
            default.chain(named).collect(),
            metadata.clone(),
        )
        .unwrap();
        let rules = [
            build(
                "seed",
                &["?g", "?s", "<urn:reach>", "?o"],
                &[&["?g", "?s", "<urn:edge>", "?o"]],
                &[],
            ),
            build(
                "transitive",
                &["?g", "?s", "<urn:reach>", "?o"],
                &[
                    &["?g", "?s", "<urn:reach>", "?middle"],
                    &["?g", "?middle", "<urn:edge>", "?o"],
                ],
                &[],
            ),
        ];
        let (pack, stats) = materialize(input, "datalog-v1", &rules).unwrap();
        assert_eq!(stats.explicit_facts, 4);
        assert_eq!(stats.inferred_facts, 6);
        assert_eq!(stats.fixpoint_iterations, 3);
        assert_eq!(pack.metadata().documents, metadata.documents);
        let predicate = pack.term_id("<urn:reach>");
        for (graph, sources) in [
            (DEFAULT_GRAPH, vec![0, 1]),
            (pack.term_id("<urn:g>").unwrap(), vec![1]),
        ] {
            let asserted = pack
                .matching(
                    None,
                    pack.term_id("<urn:edge>"),
                    None,
                    Some(graph),
                    View::Asserted,
                )
                .collect::<Vec<_>>();
            assert_eq!(asserted.len(), 2);
            assert!(
                asserted
                    .iter()
                    .all(|(row, _)| pack.sources(*row) == Some(sources.as_slice()))
            );
            let inferred = pack
                .matching(None, predicate, None, Some(graph), View::Inferred)
                .collect::<Vec<_>>();
            let pairs = inferred
                .iter()
                .map(|(_, quad)| (pack.term(quad[1]).unwrap(), pack.term(quad[3]).unwrap()))
                .collect::<BTreeSet<_>>();
            assert_eq!(
                pairs,
                BTreeSet::from([
                    ("<urn:a>", "<urn:b>"),
                    ("<urn:a>", "<urn:c>"),
                    ("<urn:b>", "<urn:c>")
                ])
            );
            assert!(
                inferred
                    .iter()
                    .all(|(row, _)| pack.sources(*row) == Some([].as_slice()))
            );
        }
    }

    #[test]
    fn materialization_rejects_a_pack_with_inferred_input() {
        let original = fixture(&[("<urn:a>", "<urn:p>", "<urn:b>")], false);
        let rows = original
            .statements()
            .map(|mut statement| {
                statement.asserted = false;
                statement
            })
            .collect();
        let input =
            PackV4::from_statements(original.terms().to_vec(), rows, original.metadata().clone())
                .unwrap();
        let error = match materialize(input, "datalog-v1", &[]) {
            Ok(_) => panic!("inferred input was accepted"),
            Err(error) => error.to_string(),
        };
        assert_eq!(
            error,
            "Pack v4 materialization requires asserted-only input"
        );
    }

    #[test]
    fn rdfs_rules_have_full_domain_range_and_graph_scope() {
        let input = fixture(
            &[
                (
                    "<urn:dog>",
                    "<http://www.w3.org/2000/01/rdf-schema#subClassOf>",
                    "<urn:animal>",
                ),
                (
                    "<urn:animal>",
                    "<http://www.w3.org/2000/01/rdf-schema#subClassOf>",
                    "<urn:life>",
                ),
                (
                    "<urn:fido>",
                    "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>",
                    "<urn:dog>",
                ),
            ],
            false,
        );
        let (pack, _) = materialize(input, "rdfs-supported-v1", &[]).unwrap();
        let t = pack
            .term_id("<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>")
            .unwrap();
        let s = pack.term_id("<urn:fido>").unwrap();
        let o = pack.term_id("<urn:life>").unwrap();
        assert_eq!(
            pack.union_triples(Some(s), Some(t), Some(o), View::Inferred)
                .count(),
            1
        );

        let isolated = fixture(
            &[
                (
                    "<urn:fido>",
                    "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>",
                    "<urn:dog>",
                ),
                (
                    "<urn:dog>",
                    "<http://www.w3.org/2000/01/rdf-schema#subClassOf>",
                    "<urn:life>",
                ),
            ],
            true,
        );
        let (pack, stats) = materialize(isolated, "rdfs-supported-v1", &[]).unwrap();
        assert_eq!(stats.inferred_facts, 0);
        assert_eq!(pack.quad_count(), 2);
    }
    #[test]
    fn rejects_invalid_or_unsafe_rule_without_publishing_pack() {
        let pack = fixture(&[("<urn:a>", "<urn:p>", "<urn:b>")], false);
        let rule = Rule {
            rule_id: "unsafe".into(),
            head: vec!["?missing".into(), "<urn:x>".into(), "?o".into()],
            body: vec![vec!["?s".into(), "<urn:p>".into(), "?o".into()]],
            filters: vec![],
        };
        assert!(materialize(pack, "datalog-v1", &[rule]).is_err());
    }
    #[test]
    fn inverse_and_symmetric_rule_profiles_match_full_scope() {
        let input = fixture(
            &[
                (
                    "<urn:p>",
                    "<http://www.w3.org/2002/07/owl#inverseOf>",
                    "<urn:q>",
                ),
                ("<urn:s>", "<urn:p>", "<urn:o>"),
                (
                    "<urn:q>",
                    "<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>",
                    "<http://www.w3.org/2002/07/owl#SymmetricProperty>",
                ),
            ],
            false,
        );
        let (pack, _) = materialize(input, "rdfs-property-chain-v1", &[]).unwrap();
        let p = pack.term_id("<urn:q>").unwrap();
        let s = pack.term_id("<urn:o>").unwrap();
        let o = pack.term_id("<urn:s>").unwrap();
        assert_eq!(
            pack.union_triples(Some(s), Some(p), Some(o), View::Inferred)
                .count(),
            1
        );
    }
    #[test]
    fn property_chain_axioms_materialize_multi_hop_closure() {
        let rdf = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#";
        let owl = "<http://www.w3.org/2002/07/owl#propertyChainAxiom>";
        let input = fixture(
            &[
                ("<urn:ancestor>", owl, "_:list1"),
                ("_:list1", &format!("{rdf}first>"), "<urn:parent>"),
                ("_:list1", &format!("{rdf}rest>"), "_:list2"),
                ("_:list2", &format!("{rdf}first>"), "<urn:parent>"),
                ("_:list2", &format!("{rdf}rest>"), &format!("{rdf}nil>")),
                ("<urn:a>", "<urn:parent>", "<urn:b>"),
                ("<urn:b>", "<urn:parent>", "<urn:c>"),
            ],
            false,
        );
        let (pack, _) = materialize(input, "rdfs-property-chain-v1", &[]).unwrap();
        let predicate = pack.term_id("<urn:ancestor>").unwrap();
        assert_eq!(
            pack.union_triples(
                pack.term_id("<urn:a>"),
                Some(predicate),
                pack.term_id("<urn:c>"),
                View::Inferred
            )
            .count(),
            1
        );
    }
    #[test]
    fn inverse_property_chain_member_preserves_orientation() {
        let rdf = "<http://www.w3.org/1999/02/22-rdf-syntax-ns#";
        let chain = "<http://www.w3.org/2002/07/owl#propertyChainAxiom>";
        let inverse = "<http://www.w3.org/2002/07/owl#inverseOf>";
        let input = fixture(
            &[
                ("<urn:childOf>", chain, "_:list"),
                ("_:list", &format!("{rdf}first>"), "_:inverse"),
                ("_:list", &format!("{rdf}rest>"), &format!("{rdf}nil>")),
                ("_:inverse", inverse, "<urn:parentOf>"),
                ("<urn:alice>", "<urn:parentOf>", "<urn:bob>"),
            ],
            false,
        );
        let (pack, _) = materialize(input, "rdfs-property-chain-v1", &[]).unwrap();
        assert_eq!(
            pack.union_triples(
                pack.term_id("<urn:bob>"),
                pack.term_id("<urn:childOf>"),
                pack.term_id("<urn:alice>"),
                View::Inferred
            )
            .count(),
            1
        );
    }
    #[test]
    fn rejects_named_graph_property_chain_axioms() {
        let pack = fixture(
            &[(
                "<urn:prop>",
                "<http://www.w3.org/2002/07/owl#propertyChainAxiom>",
                "_:list",
            )],
            true,
        );
        assert!(materialize(pack, "rdfs-property-chain-v1", &[]).is_err());
    }
}
