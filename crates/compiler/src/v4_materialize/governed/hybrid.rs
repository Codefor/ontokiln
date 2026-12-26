//! Mixed plans keep the hash candidate's order, bindings and cardinalities.
//! Replace individual builds by their original lookup, preserving all group
//! boundaries. Only prepare alternatives here, never during admission.
use super::{Plan, hash_words};
use std::cmp::Reverse;

// K23. Every replaced step had strictly lower hash work. Every released
// table was included once in scratch and in both byte estimates.
fn extra_work(fresh: u64, old: u64) -> u64 {
    fresh - old
}
fn drop_table(total: u64, rows: u64) -> u64 {
    total - 24 * rows
}

impl Plan {
    pub(super) fn hybrids(&self, rules: bool) -> Vec<Self> {
        let mut tables: Vec<_> = self
            .steps
            .iter()
            .flatten()
            .filter(|s| s.hash_slot.is_some())
            .map(|s| (s.physical_width, Reverse(s.binding.1 - s.work), s.offset))
            .collect();
        if tables.len() < 2 || self.estimated_bytes == u64::MAX {
            return Vec::new();
        }
        // All nontrivial subsets for 2..4 tables. For a larger program
        // bound the number of extra plans to 15. Prefer smaller tables,
        // breaking size ties by savings and then original position.
        tables.sort_unstable();
        let mut out = Vec::new();
        let count = tables.len();
        let mut emit = |keep: &[usize]| {
            let mut plan = self.clone();
            let mut words = plan.heads as u64;
            for step in plan.steps.iter_mut().flatten() {
                if step.hash_slot.is_none() {
                    continue;
                }
                if keep.contains(&step.offset) {
                    step.offset = words as usize;
                    words += hash_words(step.physical_width);
                } else {
                    let (access, work) = step.binding;
                    plan.work = plan.work.saturating_add(extra_work(work, step.work));
                    plan.estimated_bytes = drop_table(plan.estimated_bytes, step.physical_width);
                    if !rules {
                        plan.maximum_bytes = drop_table(plan.maximum_bytes, step.physical_width);
                    }
                    step.access = access;
                    step.work = work;
                    step.hash_slot = None;
                    step.offset = 0;
                }
            }
            plan.scratch_bytes = 4 * words;
            out.push(plan);
        };
        if count <= 4 {
            for bits in 1..(1 << count) - 1 {
                let keep: Vec<_> = tables
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| bits & (1 << i) != 0)
                    .map(|(_, t)| t.2)
                    .collect();
                emit(&keep);
            }
        } else {
            let mut keep = Vec::new();
            for t in tables.iter().take((count - 1).min(15)) {
                keep.push(t.2);
                emit(&keep);
            }
        }
        // Retain the cheapest plan for each size and discard alternatives
        // already covered by a less expensive, smaller mixed plan.
        out.sort_by_key(|p| (p.estimated_bytes, p.work));
        let mut best = None;
        out.retain(|plan| {
            if best.is_some_and(|w| w <= plan.work) {
                return false;
            }
            best = Some(plan.work);
            true
        });
        out
    }
}
