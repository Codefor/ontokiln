//! On-demand explanation of one physical Pack fact.
//!
//! Prepare once per immutable Pack and ordered user rule list. No trace store,
//! materialization or full dictionary copy. An inferred row is a search hint,
//! never a leaf. Verification checks the submitted steps, not a fresh search.
use super::{Program, Rule, binding, compile_rules, filters, normalize_rules, profile_rules};
use ontokiln_pack::v4::{DEFAULT_GRAPH, PackV4, Quad, View};
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

/// Graph, subject, predicate and object in canonical Pack spelling. Only
/// the physical default graph uses None. The union is not a physical graph.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct Fact(pub Option<String>, pub String, pub String, pub String);

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Snapshot {
    pub profile_id: String,
    pub source_tree_digest: String,
    pub semantic_fingerprint: String,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Proof {
    pub snapshot: Snapshot,
    pub steps: Vec<Step>,
}

/// References are zero-based positions in the certificate, in rule body order.
/// A variable bound to DEFAULT carries None. Every other value is an RDF term.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Step {
    Asserted {
        fact: Fact,
        document_id: String,
        sha256: String,
    },
    Apply {
        fact: Fact,
        rule: String,
        refs: Vec<usize>,
        bindings: Vec<(String, Option<String>)>,
    },
}

impl Step {
    pub fn fact(&self) -> &Fact {
        match self {
            Self::Asserted { fact, .. } | Self::Apply { fact, .. } => fact,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Limits {
    pub max_steps: usize,
    /// Total body candidates returned by Pack indexes during search.
    pub max_visits: usize,
}

impl Default for Limits {
    fn default() -> Self {
        Self {
            max_steps: 64,
            max_visits: 65_536,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Error {
    InvalidTarget,
    NotFound,
    Unsupported,
    SnapshotMismatch,
    InvalidProof,
    Exhausted,
    Unproven,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::InvalidTarget => "invalid-target: expected canonical GSPO terms",
            Self::NotFound => "not-found: target absent from this physical graph",
            Self::Unsupported => "unsupported: rule profile cannot be reconstructed",
            Self::SnapshotMismatch => "snapshot-mismatch: check sources, profile and ordered rules",
            Self::InvalidProof => "invalid-proof: submitted steps do not establish this target",
            Self::Exhausted => "exhausted: explanation budget reached",
            Self::Unproven => "unproven: no grounded derivation in this snapshot",
        })
    }
}
impl std::error::Error for Error {}

type Result<T> = std::result::Result<T, Error>;

fn spelling(pack: &PackV4, id: u32) -> String {
    pack.term(id).expect("validated Pack term").to_owned()
}

fn value(pack: &PackV4, id: u32) -> Option<String> {
    (id != DEFAULT_GRAPH).then(|| spelling(pack, id))
}

fn fact(pack: &PackV4, [g, s, p, o]: Quad) -> Fact {
    Fact(
        value(pack, g),
        spelling(pack, s),
        spelling(pack, p),
        spelling(pack, o),
    )
}

fn locate(pack: &PackV4, target: &Fact) -> Result<(usize, Quad)> {
    let term = |s: &str| pack.term_id(s).ok_or(Error::NotFound);
    let g = target
        .0
        .as_deref()
        .map(term)
        .transpose()?
        .unwrap_or(DEFAULT_GRAPH);
    pack.matching(
        Some(term(&target.1)?),
        Some(term(&target.2)?),
        Some(term(&target.3)?),
        Some(g),
        View::Closure,
    )
    .next()
    .ok_or(Error::NotFound)
}

fn validate_target(target: &Fact) -> Result<()> {
    use oxrdf::Term;
    let check = |s: &str, position| {
        let t = s.parse::<Term>().map_err(|_| Error::InvalidTarget)?;
        let ok = match position {
            2 => matches!(t, Term::NamedNode(_)),
            3 => true,
            _ => matches!(t, Term::NamedNode(_) | Term::BlankNode(_)),
        };
        if ok && t.to_string() == s {
            Ok(())
        } else {
            Err(Error::InvalidTarget)
        }
    };
    if let Some(g) = &target.0 {
        check(g, 0)?;
    }
    check(&target.1, 1)?;
    check(&target.2, 2)?;
    check(&target.3, 3)
}

struct Entry {
    name: String,
    slots: Vec<String>,
    code: Program,
}

impl Entry {
    fn allows(&self, pack: &PackV4, env: &[Option<u32>]) -> bool {
        self.code.filters.iter().all(|&(check, slot)| {
            let Some(id) = env[slot] else { return false };
            if id == DEFAULT_GRAPH {
                return false;
            }
            pack.term(id)
                .and_then(|s| s.parse::<oxrdf::Term>().ok())
                .is_some_and(|t| filters::holds(check, crate::v4::term_kind(&t)))
        })
    }

    // Replay forward from the submitted premises. Do not seed the
    // environment with the desired answer or trust the claimed bindings.
    fn instantiate(
        &self,
        pack: &PackV4,
        head: Quad,
        premises: &[usize],
    ) -> Result<Vec<(String, Option<String>)>> {
        if premises.len() != self.code.body.len() {
            return Err(Error::InvalidProof);
        }
        let mut env = vec![None; self.code.variables];
        for (pattern, &row) in self.code.body.iter().zip(premises) {
            let q = pack.quad(row).ok_or(Error::InvalidProof)?;
            if !binding::bind_atom(pattern, q, &mut env).0 {
                return Err(Error::InvalidProof);
            }
        }
        if !self.allows(pack, &env)
            || binding::atom_pattern(&self.code.head, &env) != head.map(Some)
        {
            return Err(Error::InvalidProof);
        }
        self.slots
            .iter()
            .zip(env)
            .map(|(name, id)| Ok((name.clone(), value(pack, id.ok_or(Error::InvalidProof)?))))
            .collect()
    }
}

/// The Pack must be a trusted, complete compiler artifact. This binds its
/// logical identity. Authenticate the original bytes separately at loading.
pub struct Explainer<'a> {
    pack: &'a PackV4,
    snapshot: Snapshot,
    rules: Vec<Entry>,
    by_name: BTreeMap<String, usize>,
}

impl<'a> Explainer<'a> {
    pub fn new(pack: &'a PackV4, user_rules: &[Rule]) -> Result<Self> {
        let meta = pack.metadata();
        let profile = meta.profile_id.as_str();
        if !matches!(
            profile,
            "no-rules-v1" | "rdfs-supported-v1" | "datalog-v1" | "rdfs-property-chain-v1"
        ) {
            return Err(Error::Unsupported);
        }
        let tree = format!(
            "{:x}",
            Sha256::digest(serde_json::to_vec(&meta.documents).expect("serializable documents"))
        );
        if !meta.fixpoint_reached
            || tree != meta.source_tree_digest
            || (profile == "no-rules-v1" && !user_rules.is_empty())
        {
            return Err(Error::SnapshotMismatch);
        }
        let mut recipe = profile_rules(profile).map_err(|_| Error::Unsupported)?;
        if profile == "rdfs-property-chain-v1" {
            // The compiler reads property lists before any rules run. A
            // derived first/rest or inverse edge must not alter the recipe.
            let quads: Vec<_> = [
                "<http://www.w3.org/2002/07/owl#propertyChainAxiom>",
                "<http://www.w3.org/1999/02/22-rdf-syntax-ns#first>",
                "<http://www.w3.org/1999/02/22-rdf-syntax-ns#rest>",
                "<http://www.w3.org/2002/07/owl#inverseOf>",
            ]
            .iter()
            .filter_map(|p| pack.term_id(p))
            .flat_map(|p| pack.matching(None, Some(p), None, None, View::Asserted))
            .map(|(_, q)| q)
            .collect();
            recipe.extend(
                super::property_chain_rules(pack.terms(), &quads)
                    .map_err(|_| Error::SnapshotMismatch)?,
            );
        }
        recipe.extend_from_slice(user_rules);
        let normalized = normalize_rules(&recipe).map_err(|_| Error::SnapshotMismatch)?;
        let encoded = serde_json::to_vec(&(profile, &normalized)).expect("serializable rules");
        let fingerprint = format!(
            "{:x}",
            Sha256::new()
                .chain_update(&tree)
                .chain_update(encoded)
                .finalize()
        );
        // compile_sources and no-rules materialization can both produce a
        // complete, assertion-only snapshot.
        let original = profile == "no-rules-v1"
            && meta.semantic_fingerprint
                == format!(
                    "{:x}",
                    Sha256::digest(format!("pack-v4:no-rules-v1:{tree}"))
                );
        if !original && fingerprint != meta.semantic_fingerprint {
            return Err(Error::SnapshotMismatch);
        }
        // Only constants used by this recipe need dictionary lookups.
        let mut terms = HashMap::new();
        for rule in &normalized {
            for token in std::iter::once(&rule.head).chain(&rule.body).flatten() {
                if token != "DEFAULT" && !token.starts_with('?') {
                    terms.insert(
                        token.as_str(),
                        pack.term_id(token).ok_or(Error::SnapshotMismatch)?,
                    );
                }
            }
        }
        let program = compile_rules(&normalized, &terms).map_err(|_| Error::SnapshotMismatch)?;
        let rules: Vec<_> = normalized
            .into_iter()
            .zip(program)
            .map(|(r, code)| Entry {
                name: r.rule_id,
                slots: r.slots,
                code,
            })
            .collect();
        let by_name = rules
            .iter()
            .enumerate()
            .map(|(i, r)| (r.name.clone(), i))
            .collect();
        Ok(Self {
            pack,
            rules,
            by_name,
            snapshot: Snapshot {
                profile_id: meta.profile_id.clone(),
                source_tree_digest: tree,
                semantic_fingerprint: meta.semantic_fingerprint.clone(),
            },
        })
    }

    pub fn explain(&self, target: &Fact, limits: Limits) -> Result<Proof> {
        validate_target(target)?;
        let (root, _) = locate(self.pack, target)?;
        if limits.max_steps == 0 {
            return Err(Error::Exhausted);
        }
        let mut search = Search::new(self.pack, limits.max_visits);
        if !self.pack.is_asserted(root) {
            if limits.max_steps < 2 {
                return Err(Error::Exhausted);
            }
            search.find(root, &self.rules)?;
        }
        let proof = Proof {
            snapshot: self.snapshot.clone(),
            steps: search.render(root, limits.max_steps, &self.rules)?,
        };
        // Search is a producer, never the authority for accepting a proof.
        // Check the independent target, not a target read from the last step.
        self.verify(target, &proof, limits.max_steps)?;
        Ok(proof)
    }

    /// Check exactly this proof against an independently supplied target.
    /// Only the step cap applies. No alternative witnesses are searched.
    pub fn verify(&self, target: &Fact, proof: &Proof, max_steps: usize) -> Result<()> {
        validate_target(target)?;
        if proof.snapshot != self.snapshot {
            return Err(Error::SnapshotMismatch);
        }
        if proof.steps.len() > max_steps {
            return Err(Error::Exhausted);
        }
        if proof.steps.last().map(Step::fact) != Some(target) {
            return Err(Error::InvalidProof);
        }
        let mut rows = Vec::new();
        let mut used = vec![false; proof.steps.len()];
        let mut seen = BTreeSet::new();
        for step in &proof.steps {
            let (row, quad) = locate(self.pack, step.fact()).map_err(|_| Error::InvalidProof)?;
            if !seen.insert(row) {
                return Err(Error::InvalidProof);
            }
            match step {
                Step::Asserted {
                    document_id,
                    sha256,
                    ..
                } => {
                    if !self.pack.is_asserted(row)
                        || !self.pack.sources(row).is_some_and(|ids| {
                            ids.iter().any(|&id| {
                                let d = &self.pack.metadata().documents[id as usize];
                                d.document_id == *document_id && d.sha256 == *sha256
                            })
                        })
                    {
                        return Err(Error::InvalidProof);
                    }
                }
                Step::Apply {
                    rule,
                    refs,
                    bindings,
                    ..
                } => {
                    let entry = &self.rules[*self.by_name.get(rule).ok_or(Error::InvalidProof)?];
                    if self.pack.is_asserted(row) || refs.len() != entry.code.body.len() {
                        return Err(Error::InvalidProof);
                    }
                    let mut premises = Vec::new();
                    for &index in refs {
                        premises.push(*rows.get(index).ok_or(Error::InvalidProof)?);
                        used[index] = true;
                    }
                    if entry.instantiate(self.pack, quad, &premises)? != *bindings {
                        return Err(Error::InvalidProof);
                    }
                }
            }
            rows.push(row);
        }
        // All edges point backwards. Every nonterminal node must be used.
        if used[..used.len() - 1].contains(&false) {
            return Err(Error::InvalidProof);
        }
        Ok(())
    }
}

// The work queue holds physical row IDs only. An application waiting on a
// missing premise wakes up when that premise has a grounded derivation.
struct Application {
    head: usize,
    rule: usize,
    premises: Vec<usize>,
}

struct Search<'a> {
    pack: &'a PackV4,
    visits_left: usize,
    expand: VecDeque<usize>,
    seen: BTreeSet<usize>,
    waiting: BTreeMap<usize, Vec<Application>>,
    proved: BTreeMap<usize, Application>,
}
impl<'a> Search<'a> {
    fn new(pack: &'a PackV4, visits_left: usize) -> Self {
        Self {
            pack,
            visits_left,
            expand: VecDeque::new(),
            seen: BTreeSet::new(),
            waiting: BTreeMap::new(),
            proved: BTreeMap::new(),
        }
    }

    fn find(&mut self, root: usize, rules: &[Entry]) -> Result<()> {
        self.seen.insert(root);
        self.expand.push_back(root);
        while let Some(head) = self.expand.pop_front() {
            if self.proved.contains_key(&head) {
                continue;
            }
            let goal = self.pack.quad(head).expect("known row");
            for (rule, entry) in rules.iter().enumerate() {
                let mut env = vec![None; entry.code.variables];
                if binding::bind_atom(&entry.code.head, goal, &mut env).0 {
                    let mut premises = vec![None; entry.code.body.len()];
                    self.join(entry, &mut env, head, rule, &mut premises)?;
                    if self.proved.contains_key(&root) {
                        return Ok(());
                    }
                    if self.proved.contains_key(&head) {
                        break;
                    }
                }
            }
        }
        Err(Error::Unproven)
    }

    // Only recurse over the bounded rule body (at most 16 atoms). Bind
    // graph as well as SPO, including a graph variable bound to DEFAULT.
    fn join(
        &mut self,
        entry: &Entry,
        env: &mut [Option<u32>],
        head: usize,
        rule: usize,
        premises: &mut [Option<usize>],
    ) -> Result<()> {
        // Recompute after every binding. Compare index bounds without
        // advancing any iterator. Keep body order for ties and for replay.
        let pack = self.pack;
        let next = entry
            .code
            .body
            .iter()
            .enumerate()
            .filter(|(i, _)| premises[*i].is_none())
            .map(|(i, atom)| {
                let [g, s, p, o] = binding::atom_pattern(atom, env);
                (i, atom, pack.matching(s, p, o, g, View::Closure))
            })
            .min_by_key(|(_, _, rows)| rows.size_hint().1.unwrap_or(usize::MAX));
        let Some((i, atom, rows)) = next else {
            if entry.allows(pack, env) && !premises.contains(&Some(head)) {
                self.submit(Application {
                    head,
                    rule,
                    premises: premises.iter().map(|r| r.expect("complete body")).collect(),
                });
            }
            return Ok(());
        };
        for (row, q) in rows {
            self.visits_left = self.visits_left.checked_sub(1).ok_or(Error::Exhausted)?;
            let (ok, trail) = binding::bind_atom(atom, q, env);
            if ok {
                premises[i] = Some(row);
                self.join(entry, env, head, rule, premises)?;
                premises[i] = None;
            }
            binding::undo(trail, env);
            if self.proved.contains_key(&head) {
                break;
            }
        }
        Ok(())
    }

    fn submit(&mut self, candidate: Application) {
        let mut ready = vec![candidate];
        while let Some(app) = ready.pop() {
            let head = app.head;
            if self.proved.contains_key(&head) {
                continue;
            }
            let mut missing = None;
            for &row in &app.premises {
                if !self.pack.is_asserted(row) && !self.proved.contains_key(&row) {
                    if self.seen.insert(row) {
                        self.expand.push_back(row);
                    }
                    missing.get_or_insert(row);
                }
            }
            if let Some(row) = missing {
                self.waiting.entry(row).or_default().push(app);
            } else {
                self.proved.insert(head, app);
                if let Some(more) = self.waiting.remove(&head) {
                    ready.extend(more);
                }
            }
        }
    }

    fn render(&self, root: usize, limit: usize, rules: &[Entry]) -> Result<Vec<Step>> {
        let mut stack = vec![root];
        let mut indices = BTreeMap::new();
        let mut steps = Vec::new();
        while let Some(row) = stack.pop() {
            if indices.contains_key(&row) {
                continue;
            }
            if steps.len() >= limit {
                return Err(Error::Exhausted);
            }
            let quad = self.pack.quad(row).expect("known row");
            let step = if self.pack.is_asserted(row) {
                let id = self
                    .pack
                    .sources(row)
                    .and_then(|sources| sources.first())
                    .ok_or(Error::Unproven)?;
                let doc = &self.pack.metadata().documents[*id as usize];
                Step::Asserted {
                    fact: fact(self.pack, quad),
                    document_id: doc.document_id.clone(),
                    sha256: doc.sha256.clone(),
                }
            } else {
                let app = self.proved.get(&row).ok_or(Error::Unproven)?;
                let refs: Option<Vec<usize>> = app
                    .premises
                    .iter()
                    .map(|r| indices.get(r).copied())
                    .collect();
                let Some(refs) = refs else {
                    stack.push(row);
                    stack.extend(app.premises.iter().rev());
                    continue;
                };
                let entry = &rules[app.rule];
                Step::Apply {
                    fact: fact(self.pack, quad),
                    rule: entry.name.clone(),
                    refs,
                    bindings: entry.instantiate(self.pack, quad, &app.premises)?,
                }
            };
            indices.insert(row, steps.len());
            steps.push(step);
        }
        Ok(steps)
    }
}
