//! Bounded, deterministic statistics for the first join and singleton
//! prefixes. Inspect physical positions and endpoints without walking intervals.
use super::{Cell, DEFAULT_GRAPH, Program, Task, View, atom_pattern, bind_atom, bucket};
use ontokiln_pack::v4::{Matches, Quad};
use serde::Serialize;
use std::iter::Peekable;

const STRATA: u64 = 32;

pub(super) fn allows_correlated_prefix(width: u64) -> bool {
    width > 0 && width <= 512
}

fn exact_prefix(correlated: bool, width: u64) -> bool {
    correlated && width <= 128
}

#[derive(Clone, Copy, Debug, Serialize)]
pub struct Sample {
    pub probes: u64,
    pub total_width: u64,
    pub max_width: u64,
    pub uniform: u64,
    pub fanout: u64,
}

#[derive(Clone, Copy)]
pub(super) struct JoinObservation {
    pub sample: Sample,
    pub hash_visits: Option<u64>,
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

fn singleton(physical: usize) -> bool {
    physical == 1
}

fn overlap_budget(left: u64, right: u64) -> bool {
    left <= 4096 && right <= 4096 - left
}

fn overlap_advance(left: u32, right: u32) -> (bool, bool) {
    (left <= right, right <= left)
}

fn count_bucket_entry(count: u16) -> u16 {
    count + 1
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
        let batch = if self.probes == STRATA {
            scaled(incoming.into(), self.total_width.into())
        } else {
            (u128::from(incoming) * u128::from(self.total_width)).div_ceil(self.probes.into())
        };
        u64::try_from(batch.max(1)).unwrap_or(u64::MAX)
    }
}

impl Task<'_> {
    fn bind_sample(
        &self,
        atom: &[Cell; 4],
        (id, mut q): (usize, ontokiln_pack::v4::Quad),
        env: &mut super::Env,
    ) -> Option<()> {
        if !self.visible(id) {
            return None;
        }
        if !self.is_rules() {
            if matches!(atom[0], Cell::Fixed(DEFAULT_GRAPH)) {
                q[0] = DEFAULT_GRAPH;
            } else if q[0] == DEFAULT_GRAPH {
                return None;
            }
        }
        bind_atom(atom, q, env).0.then_some(())
    }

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

    pub(super) fn hash_key(&self, atom: &[Cell; 4], bound: &[bool; 64]) -> Option<usize> {
        atom[1..].iter().find_map(|c| match *c {
            Cell::Var(v) if bound[v] && self.conditions.seed[v].is_none() => Some(v),
            _ => None,
        })
    }

    // The first observation can price a hash chain only if it bound the
    // same fresh coordinate used as the table key, with no additional keys.
    pub(super) fn samples_hash_key(
        &self,
        p: &Program,
        first: usize,
        next: usize,
        bound: &[bool; 64],
    ) -> bool {
        let atom = &p.body[next];
        let Some(key) = self.hash_key(atom, bound) else {
            return false;
        };
        let fresh = |c: &Cell| match *c {
            Cell::Var(v) if self.conditions.seed[v].is_none() => Some(v),
            _ => None,
        };
        let left_binds = |v: usize| {
            p.body[first]
                .iter()
                .any(|c| matches!(c, Cell::Var(j) if v == *j))
        };
        left_binds(key)
            && atom[1..]
                .iter()
                .filter_map(fresh)
                .all(|v| v == key || !left_binds(v))
    }

    // With fixed predicate and object, POS presents the interval in
    // subject order. A visible default-graph row is unique for each subject.
    fn subject_overlap(
        &self,
        left: &[Cell; 4],
        rows: &Matches<'_>,
        size: u64,
        right: &[Cell; 4],
        width: u64,
    ) -> Option<(u64, Option<u64>)> {
        if self.is_rules()
            || !self.optional_starts.is_empty()
            || self.skip != 0
            || self.limit != u64::MAX
            || !matches!((left[1], right[1]), (Cell::Var(a), Cell::Var(b)) if a == b)
            || !matches!(
                atom_pattern(left, &self.conditions.seed),
                [Some(DEFAULT_GRAPH), None, Some(_), Some(_)]
            )
        {
            return None;
        }
        let [Some(DEFAULT_GRAPH), None, Some(p), Some(o)] =
            atom_pattern(right, &self.conditions.seed)
        else {
            return None;
        };
        let other = self
            .pack
            .matching(None, Some(p), Some(o), None, View::Closure);
        let other_size = other.size_hint().1? as u64;
        if !overlap_budget(size, other_size) {
            return None;
        }
        let subject = |(id, [graph, subject, _, _]): (usize, Quad)| {
            (graph == DEFAULT_GRAPH && self.visible(id)).then_some(subject)
        };
        let mut left = (0..size)
            .map(|i| rows.physical_at(i as usize).and_then(subject))
            .peekable();
        let right = (0..other_size).map(|i| other.physical_at(i as usize).and_then(subject));
        if other_size == width && width > 0 {
            overlap_with_hash(width as usize, left, right)
        } else {
            Some((merge_subjects(&mut left, right.peekable(), |_| {})?, None))
        }
    }

    pub(super) fn sample(
        &self,
        p: &Program,
        first: usize,
        middle: Option<usize>,
        next: usize,
        width: u64,
    ) -> Option<JoinObservation> {
        let left = &p.body[first];
        let right = &p.body[next];
        let shared = |c: &Cell| match c {
            Cell::Var(i) if self.conditions.seed[*i].is_none() => {
                left.iter().any(|x| matches!(x,Cell::Var(j) if i==j))
            }
            _ => false,
        };
        if width == 0 || (middle.is_none() && !right[1..].iter().any(shared)) {
            return None;
        }
        let [_, s, pred, o] = atom_pattern(left, &self.conditions.seed);
        let rows = self.pack.matching(s, pred, o, None, View::Closure);
        let size = rows.size_hint().1? as u64;
        if middle.is_none()
            && size > STRATA
            && let Some((hits, hash_visits)) = self.subject_overlap(left, &rows, size, right, width)
        {
            let uniform = width.div_ceil((self.pack.term_count() as u64).max(1));
            let peak = u64::from(hits != 0);
            return Some(JoinObservation {
                sample: Sample {
                    probes: size,
                    total_width: hits,
                    max_width: peak,
                    uniform,
                    fanout: uniform.max(peak),
                },
                hash_visits,
            });
        }
        if middle.is_some() && !allows_correlated_prefix(size) {
            return None;
        }
        let exact = exact_prefix(middle.is_some(), size);
        let probes = if exact { size } else { STRATA };
        let mut sum = 0;
        let mut peak = 0;
        for i in 0..probes {
            let mut env = self.conditions.seed;
            let offset = if exact { i } else { position(size, i) };
            self.bind_sample(left, rows.physical_at(offset as usize)?, &mut env)?;
            if let Some(index) = middle {
                let atom = &p.body[index];
                let [_, s, pred, o] = atom_pattern(atom, &env);
                let rows = self.pack.matching(s, pred, o, None, View::Closure);
                if !singleton(rows.size_hint().1?) {
                    return None;
                }
                self.bind_sample(atom, rows.physical_at(0)?, &mut env)?;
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
        let observed = if exact {
            sum.div_ceil(probes)
        } else {
            rounded(sum)
        };
        let fanout = if raise(uniform, observed) {
            observed
        } else {
            uniform
        };
        Some(JoinObservation {
            sample: Sample {
                probes,
                total_width: sum,
                max_width: peak,
                uniform,
                fanout,
            },
            hash_visits: None,
        })
    }
}

fn merge_subjects(
    left: &mut Peekable<impl Iterator<Item = Option<u32>>>,
    mut right: Peekable<impl Iterator<Item = Option<u32>>>,
    mut probe: impl FnMut(u32),
) -> Option<u64> {
    let mut hits = 0;
    while let (Some(&a), Some(&b)) = (left.peek(), right.peek()) {
        let a = a?;
        let (advance_left, advance_right) = overlap_advance(a, b?);
        if advance_left {
            probe(a);
            let _ = left.next();
        }
        if advance_right {
            let _ = right.next();
        }
        hits += u64::from(advance_left && advance_right);
    }
    Some(hits)
}

// Count build buckets before merging, then price each left row as it
// advances. Finish the left cursor so the quote still checks its full range.
fn overlap_with_hash(
    width: usize,
    mut left: Peekable<impl Iterator<Item = Option<u32>>>,
    right: impl Iterator<Item = Option<u32>> + Clone,
) -> Option<(u64, Option<u64>)> {
    let mut counts = [0u16; 4096];
    let complete = right.clone().try_for_each(|subject| {
        let count = &mut counts[bucket(subject?, width)];
        *count = count_bucket_entry(*count);
        Some(())
    });
    if complete.is_none() {
        return Some((merge_subjects(&mut left, right.peekable(), |_| {})?, None));
    }

    let mut visits = 0u64;
    let mut probe = |subject| {
        visits += u64::from(counts[bucket(subject, width)]);
    };
    let hits = merge_subjects(&mut left, right.peekable(), &mut probe)?;
    let complete = left.try_for_each(|subject| {
        probe(subject?);
        Some(())
    });
    Some((hits, complete.map(|()| visits)))
}

#[cfg(test)]
mod tests {
    use super::overlap_with_hash;

    #[test]
    fn hash_overlap_counts_probe_tail_and_checks_visibility() {
        let left = [Some(1), Some(2), Some(3)];
        let build = [Some(2)];
        assert_eq!(
            overlap_with_hash(1, left.into_iter().peekable(), build.into_iter()),
            Some((1, Some(3)))
        );
        assert_eq!(
            overlap_with_hash(
                2,
                [Some(7)].into_iter().peekable(),
                [Some(1), Some(7)].into_iter()
            ),
            Some((1, Some(2)))
        );
        assert_eq!(
            overlap_with_hash(
                1,
                [Some(1), Some(2), None].into_iter().peekable(),
                build.into_iter()
            ),
            Some((1, None))
        );
        assert_eq!(
            overlap_with_hash(
                2,
                [Some(1)].into_iter().peekable(),
                [Some(1), None].into_iter()
            ),
            Some((1, None))
        );
        assert_eq!(
            overlap_with_hash(2, left.into_iter().peekable(), [Some(1), None].into_iter()),
            None
        );
    }
}
