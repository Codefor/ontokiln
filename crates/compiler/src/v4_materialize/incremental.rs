//! Opt-in rebuild of a trusted full snapshot. All IDs are local to one Pack.
//! See resume_returns_least_closure and partition_rebuild in the ground
//! Lean model. Those results do not certify the cache or this Rust adapter.
use super::*;
use crate::v4::{Source, reuse, term_remap::remap_quad};
use saturation::Completed;

#[derive(Debug, Default, Serialize, PartialEq, Eq)]
#[serde(rename_all = "snake_case")]
pub enum Mode {
    #[default]
    AssertionsOnly,
    UnchangedClosure,
    Insertions,
    PartialRederivation,
    FullAfterRemoval,
    FullAfterRecipeChange,
}

#[derive(Debug, Default, Serialize)]
pub struct Report {
    pub mode: Mode,
    pub reused_documents: usize,
    pub parsed_documents: usize,
    pub retained_inferred: usize,
    /// Unique assertions not already in the old closure, for insertion rounds.
    pub initial_delta: usize,
    pub rederived_rules: usize,
}

/// Supply the entire current, ordered source list and current rule configuration.
/// The previous Pack must come from a trusted complete build with compatible
/// parser and rule semantics. It is never modified.
pub fn rebuild(
    previous: &PackV4,
    sources: &[Source],
    profile: &str,
    rules: &[Rule],
    mut start: impl FnMut(BuildPhase),
) -> Result<(PackV4, Materialization, Report)> {
    ensure!(
        previous.metadata().fixpoint_reached,
        "incomplete previous Pack"
    );
    let (input, reused_documents) = reuse::prepare(previous, sources, &mut start)?;
    let mut report = Report {
        reused_documents,
        parsed_documents: sources.len() - reused_documents,
        ..Report::default()
    };
    start(BuildPhase::Materialize);
    let (pack, stats) = materialize_with_base(
        input,
        profile,
        rules,
        &mut start,
        Some((previous, &mut report)),
    )?;
    Ok((pack, stats, report))
}

struct Changes {
    added: HashSet<Quad>,
    retained: Vec<Quad>,
    removed_predicates: HashSet<u32>,
    promoted_predicates: HashSet<u32>,
}

// A missing mapped graph must never silently turn into the default graph.
// MAX in the removed-predicate set denotes a predicate absent from the new
// dictionary. It cannot be a fixed predicate of the unchanged program.
fn changes(base: &PackV4, dictionary: &HashMap<&str, u32>, quads: &[Quad]) -> Result<Changes> {
    let mapping: Vec<_> = base
        .terms()
        .iter()
        .map(|term| {
            dictionary
                .get(term.as_str())
                .copied()
                .unwrap_or(DEFAULT_GRAPH)
        })
        .collect();
    let mut added: HashSet<_> = quads.iter().copied().collect();
    let mut retained = Vec::new();
    let mut removed_predicates = HashSet::new();
    let mut promoted_predicates = HashSet::new();
    for row in 0..base.quad_count() {
        let old = base.quad(row).context("missing previous quad")?;
        let q = remap_quad(old, &mapping, DEFAULT_GRAPH);
        let present = old
            .into_iter()
            .zip(q)
            .all(|(a, b)| a == DEFAULT_GRAPH || b != DEFAULT_GRAPH);
        if present && added.remove(&q) {
            // A promotion changes provenance but adds nothing to the closure.
            if !base.is_asserted(row) {
                promoted_predicates.insert(q[2]);
            }
            continue;
        }
        if base.is_asserted(row) {
            removed_predicates.insert(q[2]);
        } else if present {
            retained.push(q);
        }
    }
    Ok(Changes {
        added,
        retained,
        removed_predicates,
        promoted_predicates,
    })
}

pub(super) fn attempt(
    (base, report): (&PackV4, &mut Report),
    recipe: &[u8],
    dictionary: &HashMap<&str, u32>,
    quads: &[Quad],
    seed: &[Quad],
    program: &[Program],
    kind: &[u8],
) -> Result<Option<Completed>> {
    let meta = base.metadata();
    let fingerprint = Sha256::new()
        .chain_update(meta.source_tree_digest.as_bytes())
        .chain_update(recipe)
        .finalize();
    if format!("{fingerprint:x}") != meta.semantic_fingerprint {
        report.mode = Mode::FullAfterRecipeChange;
        report.rederived_rules = program.len();
        return Ok(None);
    }
    ensure!(
        rule_contract::accepts(program),
        "RULE_INVALID: inconsistent encoded rule program"
    );
    let changes = changes(base, dictionary, quads)?;
    if !changes.removed_predicates.is_empty() {
        return rederive(changes, report, program, kind, quads);
    }
    report.retained_inferred = changes.retained.len();
    report.initial_delta = changes.added.len();
    report.mode = if changes.added.is_empty() {
        Mode::UnchangedClosure
    } else {
        Mode::Insertions
    };
    Ok(Some(resume(program, kind, seed, changes)?))
}

// Use the ordinary joins and frontier transition. The only different round
// is the first one: old/old joins were already processed in the trusted base.
fn resume(program: &[Program], kind: &[u8], seed: &[Quad], changes: Changes) -> Result<Completed> {
    let mut result = Completed {
        status: join::Status::Done,
        inferred: changes.retained,
        rounds: 0,
        evaluations: 0,
    };
    if changes.added.is_empty() || program.is_empty() {
        return Ok(result);
    }
    // Respect the same fixed-predicate projection as a cold build. A new
    // assertion outside that projection cannot trigger a rule or be a head.
    let (mut known, mut all) =
        frontier::seed::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(seed);
    let mut delta = relation::IndexedRelation::<HashMap<_, _>, HashMap<_, _>>::new();
    for q in changes.added {
        if known.contains(&q) {
            delta.insert(q);
        }
    }
    if delta.len() == 0 {
        return Ok(result);
    }
    for &q in &result.inferred {
        known.insert(q);
        all.insert(q);
    }
    loop {
        result.rounds = result.rounds.saturating_add(1);
        let mut output = HashSet::new();
        rule_status(saturation::round(
            program,
            &all,
            &delta,
            kind,
            &mut output,
            &mut result.evaluations,
        ))?;
        let Some(next) = frontier::advance(&mut known, &mut all, &mut result.inferred, output)
        else {
            break;
        };
        delta = next;
    }
    Ok(result)
}

// Reseed ALL producers of affected predicates. This removes unsupported
// cycles while restoring conclusions with a surviving alternative proof.
// A variable head can write any predicate, so use the regular full path.
fn rederive(
    changes: Changes,
    report: &mut Report,
    program: &[Program],
    kind: &[u8],
    quads: &[Quad],
) -> Result<Option<Completed>> {
    report.mode = Mode::FullAfterRemoval;
    report.rederived_rules = program.len();
    let mut affected = changes.removed_predicates;
    affected.extend(changes.promoted_predicates);
    affected.extend(changes.added.into_iter().map(|q| q[2]));
    loop {
        let before = affected.len();
        for rule in program {
            let Cell::Fixed(head) = rule.head[2] else {
                return Ok(None);
            };
            if rule.body.iter().any(|atom| match atom[2] {
                Cell::Var(_) => true,
                Cell::Fixed(id) => affected.contains(&id),
            }) {
                affected.insert(head);
            }
        }
        if before == affected.len() {
            break;
        }
    }
    let active: Vec<_> = program
        .iter()
        .filter(|rule| matches!(rule.head[2], Cell::Fixed(p) if affected.contains(&p)))
        .cloned()
        .collect();
    if active.len() == program.len() {
        return Ok(None);
    }
    let mut retained = changes.retained;
    retained.retain(|q| !affected.contains(&q[2]));
    report.mode = Mode::PartialRederivation;
    report.retained_inferred = retained.len();
    report.rederived_rules = active.len();
    let mut seed = rule_seed(&active, kind.len(), quads).into_owned();
    seed.extend_from_slice(&retained);
    let (mut result, _) =
        saturation::checked::<_, HashSet<Quad>, HashMap<_, _>, HashMap<_, _>>(&active, kind, &seed)
            .context("RULE_INVALID: inconsistent encoded rule program")?;
    result.inferred.extend(retained);
    Ok(Some(result))
}
