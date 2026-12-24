//! Bounded, deterministic statistics for the first join. Inspect the left
//! interval without advancing its cursor. Probe right endpoints only, never
//! enumerate a second interval or retain statistics across Pack lifetimes.
use super::{Cell, DEFAULT_GRAPH, Program, Task, View, atom_pattern, bind_atom};
use serde::Serialize;

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Sample {
    pub probes: u64,
    pub total_width: u64,
    pub max_width: u64,
    pub uniform: u64,
    pub fanout: u64,
}

// K21. For widths < 2^32, 32 strata and at most 32 observed intervals,
// intermediate values fit in u64 even at the maximum Pack size.
fn position(width: u64, i: u64) -> u64 {
    (2 * i + 1) * width / 64
}
#[expect(
    clippy::manual_div_ceil,
    reason = "extract addition and division as Lean arithmetic"
)]
fn rounded(sum: u64) -> u64 {
    (sum + 31) / 32
}
fn raise(uniform: u64, observed: u64) -> bool {
    observed > uniform
}

// Price endpoint work per lookup, but round expected output once for the
// whole input. Rounding each sparse probe up to one inflates later joins.
#[expect(
    clippy::manual_div_ceil,
    reason = "extract widened arithmetic for Lean"
)]
fn scaled(incoming: u128, total: u128) -> u128 {
    (incoming * total + 31) / 32
}
impl Sample {
    pub(super) fn rows(&self, incoming: u64) -> u64 {
        if incoming == 0 {
            return 0;
        }
        let batch = scaled(incoming.into(), self.total_width.into());
        u64::try_from(batch.max(1)).unwrap_or(u64::MAX)
    }
}

impl Task<'_> {
    // Reordering may move an observed candidate later in the group. Its
    // sample is usable only until a new coordinate becomes bound.
    pub(super) fn same_keys(
        &self,
        p: &Program,
        first: usize,
        next: usize,
        bound: &[bool; 64],
    ) -> bool {
        p.body[next][1..].iter().all(|cell| match cell {
            Cell::Fixed(_) => true,
            Cell::Var(v) => {
                !bound[*v]
                    || self.conditions.seed[*v].is_some()
                    || p.body[first]
                        .iter()
                        .any(|a| matches!(a,Cell::Var(j) if v==j))
            }
        })
    }

    pub(super) fn sample(
        &self,
        p: &Program,
        first: usize,
        next: usize,
        width: u64,
    ) -> Option<Sample> {
        let left = &p.body[first];
        let right = &p.body[next];
        let shared = |c: &Cell| match c {
            Cell::Var(i) if self.conditions.seed[*i].is_none() => {
                left.iter().any(|x| matches!(x,Cell::Var(j) if i==j))
            }
            _ => false,
        };
        if width == 0 || !right[1..].iter().any(shared) {
            return None;
        }
        let [_, s, pred, o] = atom_pattern(left, &self.conditions.seed);
        let rows = self.pack.matching(s, pred, o, None, View::Closure);
        let size = rows.size_hint().1? as u64;
        let mut sum = 0;
        let mut peak = 0;
        for i in 0..32 {
            let (id, mut q) = rows.physical_at(position(size, i) as usize)?;
            if !self.visible(id) {
                return None;
            }
            if !self.is_rules() {
                if matches!(left[0], Cell::Fixed(DEFAULT_GRAPH)) {
                    q[0] = DEFAULT_GRAPH;
                } else if q[0] == DEFAULT_GRAPH {
                    return None;
                }
            }
            let mut env = self.conditions.seed;
            if !bind_atom(left, q, &mut env).0 {
                return None;
            }
            let [_, s, pred, o] = atom_pattern(right, &env);
            let matched = self
                .pack
                .matching(s, pred, o, None, View::Closure)
                .size_hint()
                .1? as u64;
            sum += matched;
            peak = peak.max(matched);
        }
        let uniform = width.div_ceil((self.pack.term_count() as u64).max(1));
        let observed = rounded(sum);
        let fanout = if raise(uniform, observed) {
            observed
        } else {
            uniform
        };
        Some(Sample {
            probes: 32,
            total_width: sum,
            max_width: peak,
            uniform,
            fanout,
        })
    }
}
