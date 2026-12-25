//! In-memory positive-rule fixpoint over physical RDF quads.
//!
//! The rule representation and built-in RDFS rules follow Full's admitted
//! ontology-rule-ir/v1 profile, but runtime relationships remain integer IDs.
//! These rules operate on the physical default graph unless an atom explicitly
//! declares a graph. The SPARQL default-graph union is NOT a rule input scope.
use crate::v4::{
    BuildPhase, CompiledSources, source_statements, source_statements_checked, term_kind,
};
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
use binding::Cell;
#[path = "v4_materialize/bucket_key.rs"]
mod bucket_key;
mod buckets;
#[path = "v4_materialize/candidates.rs"]
mod candidates;
#[path = "v4_materialize/relation.rs"]
mod relation;

mod constants;
#[path = "v4_materialize/filters.rs"]
mod filters;
use filters::Check;
#[path = "v4_materialize/frontier.rs"]
mod frontier;
pub mod governed;
#[path = "v4_materialize/head.rs"]
mod head;
pub mod incremental;
mod index_plan;
#[path = "v4_materialize/join.rs"]
mod join;
mod rule_admission;
mod rule_batch;
#[path = "v4_materialize/rule_contract.rs"]
mod rule_contract;
#[path = "v4_materialize/rule_ir.rs"]
mod rule_ir;
mod rule_plan;
mod rule_text;
#[path = "v4_materialize/saturation.rs"]
mod saturation;
mod saturation_control;
#[path = "v4_materialize/slot_plan.rs"]
mod slot_plan;
pub mod witness;

#[derive(Clone)]
struct Program {
    head: [Cell; 4],
    body: Vec<[Cell; 4]>,
    filters: Vec<(Check, usize)>,
    variables: usize,
}

struct Missing<'a> {
    old: &'a [String],
    extra: BTreeSet<String>,
}

impl constants::Dictionary<&str> for Missing<'_> {
    fn known(&self, key: &str) -> bool {
        self.old
            .binary_search_by(|word| word.as_str().cmp(key))
            .is_ok()
    }

    fn insert(&mut self, key: &str) {
        self.extra.insert(key.to_owned());
    }
}

struct RdfCodec;

impl rule_text::Codec<&str, Term, String, <Term as std::str::FromStr>::Err> for RdfCodec {
    fn bytes<'a>(value: &'a &str) -> &'a [u8] {
        value.as_bytes()
    }
    fn copy(value: &str) -> String {
        value.to_owned()
    }
    fn parse(value: &str) -> Result<Term, <Term as std::str::FromStr>::Err> {
        value.parse()
    }
    fn kind(term: &Term) -> u8 {
        term_kind(term)
    }
    fn emit(term: &Term) -> String {
        term.to_string()
    }
}

fn atom(values: &[String]) -> Result<[String; 4]> {
    use rule_text::Invalid;
    let mut inputs = [""; 4];
    ensure!(
        values.len() <= inputs.len(),
        "RULE_INVALID: atoms need 3 or 4 terms"
    );
    for (target, value) in inputs.iter_mut().zip(values) {
        *target = value;
    }
    let cells = rule_ir::frame(&inputs[..values.len()], "DEFAULT")
        .context("RULE_INVALID: atoms need 3 or 4 terms")?;
    rule_text::row::<_, _, _, _, slot_plan::Text, RdfCodec>(&cells, "DEFAULT").map_err(|error| {
        anyhow::anyhow!(match error {
            Invalid::Default => "RULE_INVALID: DEFAULT only in graph position",
            Invalid::Variable => "RULE_INVALID: invalid variable",
            Invalid::Term(source) =>
                return anyhow::Error::new(source).context("RULE_INVALID: invalid RDF term"),
            Invalid::Predicate => "RULE_INVALID: predicate must be an IRI",
            Invalid::NotResource => "RULE_INVALID: subject/graph must be an IRI or blank node",
        })
    })
}

// The serialized recipe retains exactly the original four public fields.
#[derive(Serialize)]
struct Normalized {
    rule_id: String,
    head: [String; 4],
    body: Vec<[String; 4]>,
    filters: Vec<Filter>,
    #[serde(skip)]
    slots: Vec<String>,
    #[serde(skip)]
    checks: Vec<(Check, usize)>,
}

fn tokens(row: &[String; 4]) -> [rule_ir::Token<&str>; 4] {
    row.each_ref().map(|value| {
        rule_text::token::<_, _, _, _, slot_plan::Text, RdfCodec>(value.as_str(), "DEFAULT")
    })
}

impl<'a> rule_admission::Header<'a, &'a str> for Rule {
    fn id(&'a self) -> &'a str {
        &self.rule_id
    }
    fn body_len(&self) -> usize {
        self.body.len()
    }
}

fn normalize_rules(rules: &[Rule]) -> Result<Vec<Normalized>> {
    use rule_admission::Invalid;
    use rule_plan::InvalidFilter;
    rule_admission::validate(
        rules,
        HashSet::new(),
        "",
        slot_plan::Text,
        |rule: &Rule| -> Result<Normalized> {
            let body = rule_batch::traverse(&rule.body, |a: &Vec<String>| atom(a))?;
            let head = atom(&rule.head)?;
            let rows: Vec<_> = body.iter().map(tokens).collect();
            let names = rule_plan::slots::<_, slot_plan::Text>(rows.as_flattened());
            if let Some(h) = rule_plan::unbound::<_, slot_plan::Text>(&names, &tokens(&head)) {
                bail!("UNSAFE_RULE: unbound head variable {h}");
            }
            let checks = rule_batch::traverse(&rule.filters, |f: &Filter| {
                rule_plan::resolve::<_, slot_plan::Text>(
                    &names,
                    &f.var,
                    &f.op,
                    "isIRI",
                    "isResource",
                    "isLiteral",
                )
            })
            .map_err(|e| {
                anyhow::anyhow!(match e {
                    InvalidFilter::Unbound => "UNSUPPORTED_RULE_PROFILE: unbound filter variable",
                    InvalidFilter::Unsupported =>
                        "UNSUPPORTED_RULE_PROFILE: unsupported term-kind filter",
                })
            })?;
            let slots = names.into_iter().map(str::to_owned).collect();
            Ok(Normalized {
                rule_id: rule.rule_id.clone(),
                head,
                body,
                filters: rule.filters.clone(),
                slots,
                checks,
            })
        },
    )
    .map_err(|error| match error {
        Invalid::Id => anyhow::anyhow!("RULE_INVALID: duplicate or empty rule id"),
        Invalid::Arity => anyhow::anyhow!("RULE_INVALID: rule requires 1..16 atoms"),
        Invalid::Rule(source) => source,
    })
}

// Both the source compiler and constant expansion assign IDs in spelling order.
struct SortedVocabulary<'a>(&'a [String]);

impl rule_ir::Vocabulary<&str> for SortedVocabulary<'_> {
    fn id(&self, key: &str) -> Option<u32> {
        let index = self
            .0
            .binary_search_by(|word| word.as_str().cmp(key))
            .ok()?;
        u32::try_from(index).ok()
    }
}

fn compile_rules(
    rules: &[Normalized],
    terms: &impl for<'a> rule_ir::Vocabulary<&'a str>,
) -> Result<Vec<Program>> {
    rule_batch::traverse(rules, |rule: &Normalized| {
        let slots: Vec<_> = rule.slots.iter().map(String::as_str).collect();
        let body: Vec<_> = rule.body.iter().map(tokens).collect();
        rule_plan::lower::<_, slot_plan::Text, _>(
            terms,
            &slots,
            &tokens(&rule.head),
            &body,
            rule.checks.clone(),
            DEFAULT_GRAPH,
        )
        .context("missing normalized rule term or variable")
    })
}

fn rule_status(status: join::Status) -> Result<()> {
    match status {
        join::Status::Done => Ok(()),
        join::Status::UnboundFilter => bail!("unbound term-kind filter"),
        join::Status::UnboundHead => bail!("unbound rule head"),
        join::Status::DefaultInTerm => bail!("RULE_INVALID: DEFAULT only in graph position"),
        join::Status::InvalidKind => bail!("RULE_INVALID: derived quad has invalid RDF term kinds"),
    }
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
    materialize_compiled(input, profile, user_rules, &mut |_| {})
}

// Only the iterators, spelling comparison and RDF parser are adapters.
// Keep both sorted inputs streaming, with at most one pending word each.
trait Words<T> {
    fn pull(&mut self) -> Option<T>;
}

impl<T, I: Iterator<Item = T>> Words<T> for I {
    fn pull(&mut self) -> Option<T> {
        self.next()
    }
}

trait Spelling {
    type Error;
    fn before(&self, other: &Self) -> bool;
    fn parse_kind(&self) -> std::result::Result<u8, Self::Error>;
}

impl Spelling for String {
    type Error = anyhow::Error;
    fn before(&self, other: &Self) -> bool {
        self < other
    }
    fn parse_kind(&self) -> Result<u8> {
        Ok(term_kind(&self.parse::<Term>()?))
    }
}

struct Expanded<T> {
    words: Vec<T>,
    kinds: Vec<u8>,
    mapping: Vec<u32>,
}

fn expand_terms<T: Spelling, I: Words<T>, C: Words<T>>(
    mut original: I,
    old_kinds: &[u8],
    mut additions: C,
    output: Expanded<T>,
) -> std::result::Result<Expanded<T>, T::Error> {
    let Expanded {
        mut words,
        mut kinds,
        mut mapping,
    } = output;
    let mut old = 0;
    let mut current = original.pull();
    let mut extra = additions.pull();
    loop {
        let insert = match (&current, &extra) {
            (Some(word), Some(next)) => next.before(word),
            (None, Some(_)) => true,
            (_, None) => false,
        };
        if insert {
            let next = extra.expect("pending rule constant");
            kinds.push(next.parse_kind()?);
            words.push(next);
            extra = additions.pull();
        } else if let Some(word) = current {
            mapping[old] = words.len() as u32;
            words.push(word);
            kinds.push(old_kinds[old]);
            old += 1;
            current = original.pull();
        } else {
            return Ok(Expanded {
                words,
                kinds,
                mapping,
            });
        }
    }
}

// A positive program with fixed predicates can neither read nor derive any
// other predicate. Keep heads too: a head may already be asserted, even when
// no body reads it. A variable in either position needs the entire relation.
fn rule_seed<'a>(
    program: &[Program],
    terms: usize,
    quads: &'a [Quad],
) -> std::borrow::Cow<'a, [Quad]> {
    use std::borrow::Cow;
    let mut used = Vec::new();
    for rule in program {
        for atom in std::iter::once(&rule.head).chain(&rule.body) {
            let Cell::Fixed(id) = atom[2] else {
                return Cow::Borrowed(quads);
            };
            used.push(id);
        }
    }
    if used.is_empty() {
        return Cow::Borrowed(&[]);
    }
    let mut active = vec![false; terms];
    for id in used {
        active[id as usize] = true;
    }
    let keep = |q: &&Quad| active[q[2] as usize];
    let count = quads.iter().filter(keep).count();
    // Dense programs already need most rows. Avoid a second large buffer.
    if count > quads.len() / 2 {
        return Cow::Borrowed(quads);
    }
    let mut selected = Vec::with_capacity(count);
    selected.extend(quads.iter().filter(keep).copied());
    Cow::Owned(selected)
}

pub(crate) fn materialize_compiled(
    input: CompiledSources,
    profile: &str,
    user_rules: &[Rule],
    start: &mut impl FnMut(BuildPhase),
) -> Result<(PackV4, Materialization)> {
    materialize_with_base(input, profile, user_rules, start, None)
}

pub(crate) fn materialize_compiled_checked(
    input: CompiledSources,
    profile: &str,
    user_rules: &[Rule],
    check: crate::v4::PrepareCheck<'_>,
) -> Result<(PackV4, Materialization)> {
    materialize_inner::<true>(input, profile, user_rules, &mut |_| {}, None, check)
}

fn materialize_with_base(
    input: CompiledSources,
    profile: &str,
    user_rules: &[Rule],
    start: &mut impl FnMut(BuildPhase),
    base: Option<(&PackV4, &mut incremental::Report)>,
) -> Result<(PackV4, Materialization)> {
    materialize_inner::<false>(input, profile, user_rules, start, base, &|| Ok(()))
}

fn materialize_inner<const CHECKED: bool>(
    mut input: CompiledSources,
    profile: &str,
    user_rules: &[Rule],
    start: &mut impl FnMut(BuildPhase),
    base: Option<(&PackV4, &mut incremental::Report)>,
    check: crate::v4::PrepareCheck<'_>,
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
        start(BuildPhase::Pack);
        if CHECKED {
            check()?;
        }
        let pack = if CHECKED {
            input.into_pack_checked(check)?
        } else {
            input.into_pack()?
        };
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
    if CHECKED {
        check()?;
    }
    let atoms = rules
        .iter()
        .flat_map(|rule| std::iter::once(&rule.head).chain(&rule.body).map(tokens));
    let constants = constants::collect(
        atoms,
        Missing {
            old: &input.terms,
            extra: BTreeSet::new(),
        },
    )
    .extra;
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
        let capacity = input.terms.len() + constants.len();
        let output = Expanded {
            mapping: vec![0; input.terms.len()],
            words: Vec::with_capacity(capacity),
            kinds: Vec::with_capacity(capacity),
        };
        let Expanded {
            words,
            kinds,
            mapping,
        } = expand_terms(
            input.terms.into_iter(),
            &input.kind,
            constants.into_iter(),
            output,
        )?;
        for quad in &mut quads {
            *quad = crate::v4::term_remap::remap_quad(*quad, &mapping, DEFAULT_GRAPH);
        }
        (words, kinds)
    };
    let program = compile_rules(&rules, &SortedVocabulary(&vocabulary))?;
    if CHECKED {
        check()?;
    }
    let seed = rule_seed(&program, kind.len(), &quads);
    let recipe = serde_json::to_vec(&(profile, &rules))?;
    if CHECKED {
        check()?;
    }
    let resumed = match base {
        Some(previous) => {
            let dictionary: HashMap<_, _> = vocabulary
                .iter()
                .enumerate()
                .map(|(id, term)| (term.as_str(), id as u32))
                .collect();
            incremental::attempt(
                previous,
                &recipe,
                &dictionary,
                &quads,
                &seed,
                &program,
                &kind,
            )?
        }
        None => None,
    };
    let result = if let Some(result) = resumed {
        result
    } else if CHECKED {
        saturation_control::run::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(
            &program, &kind, &seed, check,
        )?
    } else {
        let (result, _) = saturation::checked::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(
            &program, &kind, &seed,
        )
        .context("RULE_INVALID: inconsistent encoded rule program")?;
        result
    };
    rule_status(result.status)?;
    let inferred = result.inferred;
    let inferred_facts = inferred.len();
    drop((seed, program, kind));
    start(BuildPhase::Pack);
    if CHECKED {
        check()?;
    }
    let mut metadata = input.metadata;
    metadata.profile_id = profile.into();
    metadata.fixpoint_reached = true;
    metadata.semantic_fingerprint = format!(
        "{:x}",
        Sha256::digest([metadata.source_tree_digest.as_bytes(), &recipe].concat())
    );
    let pack = if CHECKED {
        let rows = source_statements_checked(
            quads,
            input.source_offsets,
            input.source_ids,
            inferred,
            check,
        )?;
        PackV4::from_sorted_statements_checked(vocabulary, rows, metadata, check)?
    } else {
        let mut rows = source_statements(
            quads,
            input.source_offsets,
            input.source_ids,
            inferred_facts,
        )?;
        rows.extend(inferred.into_iter().map(|quad| Statement {
            quad,
            asserted: false,
            sources: vec![],
        }));
        PackV4::from_sorted_statements(vocabulary, rows.sorted(), metadata)?
    };
    // Count distinct assertions after compaction, including every dormant predicate.
    let explicit_facts = pack
        .quad_count()
        .checked_sub(inferred_facts)
        .context("inconsistent inferred fact count")?;
    let stats = Materialization {
        explicit_facts,
        inferred_facts,
        fixpoint_iterations: result.rounds,
        executed_rule_evaluations: result.evaluations,
    };
    Ok((pack, stats))
}

#[cfg(test)]
mod tests {
    use super::relation::Relation;
    use super::*;
    use ontokiln_pack::v4::{Document, Metadata, Statement, View};

    #[test]
    fn checked_materialization_does_not_enter_pack_when_the_request_stops() {
        use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};
        for (profile, checks_before_pack) in [("no-rules-v1", 0), ("datalog-v1", 5)] {
            let input = CompiledSources {
                terms: vec!["<urn:t>".into()],
                quads: vec![[DEFAULT_GRAPH, 0, 0, 0]],
                source_offsets: vec![],
                source_ids: vec![0],
                metadata: Metadata::new("no-rules-v1", true),
                kind: vec![b'I'],
            };
            let checks = AtomicUsize::new(0);
            let outcome = materialize_compiled_checked(input, profile, &[], &|| {
                ensure!(
                    checks.fetch_add(1, Relaxed) < checks_before_pack,
                    "pack stage stopped"
                );
                Ok(())
            });
            assert_eq!(outcome.err().unwrap().to_string(), "pack stage stopped");
            assert_eq!(checks.load(Relaxed), checks_before_pack + 1);
        }
    }

    #[test]
    fn materialization_seed_borrows_dense_predicates() {
        use std::borrow::Cow;
        let rule = |predicate| Program {
            head: [
                Cell::Fixed(DEFAULT_GRAPH),
                Cell::Var(0),
                predicate,
                Cell::Var(1),
            ],
            body: vec![],
            filters: vec![],
            variables: 2,
        };
        for n in 0..=17 {
            for hits in 0..=n {
                let input: Vec<Quad> = (0..n)
                    .map(|i| [DEFAULT_GRAPH, i, u32::from(i < hits), 0])
                    .collect();
                let seed = rule_seed(&[rule(Cell::Fixed(1))], 2, &input);
                if 2 * hits > n {
                    assert!(matches!(seed, Cow::Borrowed(_)), "cost-seedcopy");
                    assert_eq!(&*seed, &input);
                } else {
                    assert!(matches!(seed, Cow::Owned(_)), "cost-seedcopy");
                    assert_eq!(&*seed, &input[..hits as usize]);
                }
                assert!(matches!(
                    rule_seed(&[rule(Cell::Var(2))], 2, &input),
                    Cow::Borrowed(_)
                ));
                assert!(rule_seed(&[], 2, &input).is_empty());
            }
        }
    }

    #[test]
    fn actual_bucket_wiring_never_discards_a_full_scan_match() {
        let quads = [
            [DEFAULT_GRAPH, 1, 2, 3],
            [4, 1, 2, 4],
            [4, 3, 2, 4],
            [DEFAULT_GRAPH, 1, 4, 3],
            [4, 3, 4, 2],
        ];
        let mut relation = Relation::new();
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
    fn rule_ir_compiles_default_graph_and_explicit_gspo_without_permuting_terms() {
        let rule = build(
            "transport",
            &["?o", "<urn:q>", "?s"],
            &[&["<urn:g>", "?s", "<urn:p>", "?o"]],
            &[("isResource", "?o")],
        );
        let normalized = normalize_rules(&[rule]).unwrap();
        assert_eq!(normalized[0].head, ["DEFAULT", "?o", "<urn:q>", "?s"]);
        assert_eq!(normalized[0].body[0], ["<urn:g>", "?s", "<urn:p>", "?o"]);
        let dictionary = HashMap::from([("<urn:g>", 7), ("<urn:p>", 3), ("<urn:q>", 11)]);
        let encoded = compile_rules(&normalized, &dictionary).unwrap();
        assert_eq!(encoded[0].variables, 2);
        assert!(matches!(
            encoded[0].body[0],
            [Cell::Fixed(7), Cell::Var(0), Cell::Fixed(3), Cell::Var(1)]
        ));
        assert!(matches!(
            encoded[0].head,
            [
                Cell::Fixed(DEFAULT_GRAPH),
                Cell::Var(1),
                Cell::Fixed(11),
                Cell::Var(0)
            ]
        ));
        assert!(matches!(&encoded[0].filters[..], [(Check::Resource, 1)]));
        assert!(compile_rules(&normalized, &HashMap::new()).is_err());
    }

    #[test]
    fn rule_compilation_uses_the_sorted_vocabulary_positions() {
        use rule_ir::Vocabulary;

        let words = ["\"a\"", "<urn:g>", "<urn:p>", "<urn:q>"].map(str::to_owned);
        let dictionary = SortedVocabulary(&words);
        assert_eq!(dictionary.id("\"a\""), Some(0));
        assert_eq!(dictionary.id("<urn:outside>"), None);
        assert_eq!(SortedVocabulary(&[]).id("<urn:g>"), None);
        let rule = build(
            "copy",
            &["?s", "<urn:q>", r#""\u0061""#],
            &[&["<urn:g>", "?s", "<urn:p>", "?o"]],
            &[],
        );
        let normalized = normalize_rules(&[rule]).unwrap();
        let program = compile_rules(&normalized, &dictionary).unwrap();
        assert!(matches!(
            program[0].head,
            [
                Cell::Fixed(DEFAULT_GRAPH),
                Cell::Var(0),
                Cell::Fixed(3),
                Cell::Fixed(0)
            ]
        ));
        assert!(matches!(
            program[0].body[0],
            [Cell::Fixed(1), Cell::Var(0), Cell::Fixed(2), Cell::Var(1)]
        ));
        assert!(compile_rules(&normalized, &SortedVocabulary(&words[..3])).is_err());
    }

    #[test]
    fn normalized_batches_keep_order_and_use_the_written_rdf_key() {
        let first = build(
            "one",
            &["?s", "<urn:q>", r#""\u0061""#],
            &[&["?s", "<urn:p>", r#""\u0062""#]],
            &[],
        );
        let second = build(
            "two",
            &["?s", "<urn:r>", "?v"],
            &[&["?s", "<urn:q>", "?v"], &["?s", "<urn:p>", "?w"]],
            &[("isLiteral", "?w"), ("isIRI", "?s")],
        );
        let normalized = normalize_rules(&[first, second]).unwrap();
        assert_eq!(normalized.len(), 2);
        assert_eq!(normalized[0].head[3], "\"a\"");
        assert_eq!(normalized[0].body[0][3], "\"b\"");
        assert_eq!(normalized[1].rule_id, "rdfs-v1:two");
        let mut terms = HashMap::from([
            ("<urn:p>", 1),
            ("<urn:q>", 2),
            ("<urn:r>", 3),
            ("\"a\"", 4),
            ("\"b\"", 5),
        ]);
        let program = compile_rules(&normalized, &terms).unwrap();
        assert_eq!(program.len(), 2);
        assert!(matches!(program[0].head[3], Cell::Fixed(4)));
        assert!(matches!(program[0].body[0][3], Cell::Fixed(5)));
        assert!(matches!(program[1].head[2], Cell::Fixed(3)));
        assert!(matches!(
            &program[1].filters[..],
            [(Check::Literal, 2), (Check::Iri, 0)]
        ));
        assert_eq!(program[1].body.len(), 2);
        terms.remove("<urn:r>");
        assert!(compile_rules(&normalized, &terms).is_err());
    }

    #[test]
    fn late_failure_rejects_the_batch_and_skips_successors() {
        let good = build(
            "ok",
            &["?s", "<urn:q>", "?o"],
            &[&["?s", "<urn:p>", "?o"]],
            &[],
        );
        let mut bad = good.clone();
        bad.rule_id = "later".to_owned();
        bad.body
            .push(vec!["?o".into(), "<urn:q>".into(), "invalid".into()]);
        let err = normalize_rules(&[good.clone(), bad, good]).err().unwrap();
        assert_eq!(err.to_string(), "RULE_INVALID: invalid RDF term");
        assert!(err.source().is_some());
        let mut called = Vec::new();
        let result = rule_batch::traverse(&[7, 2, 9], |x: &i32| {
            called.push(*x);
            if *x == 2 { Err(2) } else { Ok(*x) }
        });
        assert_eq!(result, Err(2));
        assert_eq!(called, [7, 2]);
        assert!(normalize_rules(&[]).unwrap().is_empty());
        assert!(compile_rules(&[], &HashMap::new()).unwrap().is_empty());
    }

    #[test]
    fn canonical_recipe_and_repeated_atoms_survive_slot_planning() {
        let mut input = build(
            "repeat",
            &["?s", "<urn:r>", "?o"],
            &[&["?s", "<urn:p>", "?o"], &["?s", "<urn:p>", "?o"]],
            &[("isResource", "?s"), ("isResource", "?s")],
        );
        let normalized = normalize_rules(std::slice::from_ref(&input)).unwrap();
        let mut expected = input.clone();
        expected.head.insert(0, "DEFAULT".to_owned());
        for atom in &mut expected.body {
            atom.insert(0, "DEFAULT".to_owned());
        }
        // The bytes consumed by the semantic fingerprint must not gain plan fields.
        assert_eq!(
            serde_json::to_vec(&("datalog-v1", &normalized)).unwrap(),
            serde_json::to_vec(&("datalog-v1", [expected])).unwrap(),
        );
        let terms = HashMap::from([("<urn:p>", 1), ("<urn:r>", 2)]);
        let program = compile_rules(&normalized, &terms).unwrap();
        assert_eq!(program[0].variables, 2);
        assert_eq!(program[0].body.len(), 2);
        for atom in &program[0].body {
            assert!(matches!(
                atom,
                [
                    Cell::Fixed(DEFAULT_GRAPH),
                    Cell::Var(0),
                    Cell::Fixed(1),
                    Cell::Var(1)
                ]
            ));
        }
        assert!(matches!(
            &program[0].filters[..],
            [(Check::Resource, 0), (Check::Resource, 0)]
        ));
        input.filters[1].var = "?unknown".into();
        assert!(normalize_rules(std::slice::from_ref(&input)).is_err());
        input.filters[1].var = "?o".into();
        input.filters[1].op = "isIri".into();
        assert!(normalize_rules(&[input]).is_err());
    }

    #[test]
    fn rule_ir_constant_admission_depends_on_column_not_spelling() {
        for terms in [
            vec!["<urn:s>", "_:p", "<urn:o>"],
            vec!["<urn:s>", "\"p\"", "<urn:o>"],
            vec!["\"g\"", "<urn:s>", "<urn:p>", "<urn:o>"],
            vec!["\"s\"", "<urn:p>", "<urn:o>"],
            vec!["<urn:s>", "<urn:p>", "DEFAULT"],
            vec!["?invalid-name", "<urn:p>", "<urn:o>"],
            vec!["<urn:s>", "<urn:p>"],
        ] {
            let input = terms.iter().map(ToString::to_string).collect::<Vec<_>>();
            assert!(atom(&input).is_err(), "invalid atom accepted: {terms:?}");
        }
        let input = ["DEFAULT", "_:s", "<urn:p>", "\"o\""].map(str::to_owned);
        assert_eq!(atom(&input).unwrap(), input);
    }

    #[test]
    fn rule_ir_requires_nonempty_unique_ids_and_exact_filter_names() {
        let rule = build(
            "rule",
            &["?s", "<urn:q>", "?o"],
            &[&["?s", "<urn:p>", "?o"]],
            &[("isIRI", "?s")],
        );
        assert!(normalize_rules(std::slice::from_ref(&rule)).is_ok());
        assert!(normalize_rules(&[rule.clone(), rule.clone()]).is_err());
        let empty = Rule {
            rule_id: String::new(),
            ..rule.clone()
        };
        assert!(normalize_rules(&[empty]).is_err());
        let mut rule = rule;
        for text in ["isIri", "isLiteral ", " isResource", "isBlank", ""] {
            rule.filters[0].op = text.to_owned();
            assert!(normalize_rules(std::slice::from_ref(&rule)).is_err());
        }
        for text in ["isIRI", "isResource", "isLiteral"] {
            rule.filters[0].op = text.to_owned();
            let normalized = normalize_rules(std::slice::from_ref(&rule)).unwrap();
            assert!(matches!(
                (text, normalized[0].checks[0]),
                ("isIRI", (Check::Iri, 0))
                    | ("isResource", (Check::Resource, 0))
                    | ("isLiteral", (Check::Literal, 0))
            ));
        }
        for n in [0, 1, 16, 17] {
            let mut sized = rule.clone();
            sized.body = vec![rule.body[0].clone(); n];
            assert_eq!(normalize_rules(&[sized]).is_ok(), (1..=16).contains(&n));
        }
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
