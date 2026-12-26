//! DISTINCT is applied to projected mappings, before OFFSET and LIMIT.
//! All state except a single ordered key lives in the request's fixed slab.
use super::{Access, Cell, Env, Execution, NIL, Output, Run, Step, Task, bucket, hash};
use serde::Serialize;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum Reduction {
    None,
    Runs,
    Bitmap,
    Table,
}

// K19. The last bitmap position represents an unbound projected column.
// Pack IDs are strictly below u32::MAX. Projections have at most 64 columns.
fn bitmap_words(terms: u64) -> u64 {
    (terms + 32) / 32
}
fn entry_words(columns: u64) -> u64 {
    1 + columns
}
fn prefer_bits(bitmap: u64, linked: u64) -> bool {
    bitmap <= linked
}
fn keep_key(count: bool, bound: bool, seen: bool) -> bool {
    !seen && (!count || bound)
}

impl Task<'_> {
    pub(super) fn key_limit(&self, rows: u64) -> u64 {
        if self.limit == 0 {
            return 0;
        }
        let demand = rows.min(self.limit.saturating_add(self.skip));
        if !self.distinct {
            return demand;
        }
        let ids = self.pack.term_count() as u64 + 1;
        self.slots
            .iter()
            .flatten()
            .fold(1u64, |n, _| n.saturating_mul(ids))
            .min(demand)
    }

    // The first input is mandatory. After filtering constants, its first
    // varying index column is ordered. Nested probes never interleave parents.
    fn ordered_key(&self, first: &Step) -> bool {
        let [Some(key)] = self.slots.as_slice() else {
            return false;
        };
        let order = match first.access {
            Access::Scan | Access::Spo => [1, 2, 3, 0],
            Access::Pos => [2, 3, 1, 0],
            Access::Osp => [3, 1, 2, 0],
        };
        let atom = self.program[0].body[first.atom];
        order.into_iter().find_map(|i| match atom[i] {
            Cell::Var(v) => Some(v),
            _ => None,
        }) == Some(*key)
    }

    /// Return the reduction and its initial word count before join tables.
    pub(super) fn reduction(&self, steps: &[Vec<Step>], rows: u64) -> (Reduction, usize) {
        if self.is_rules() {
            return (Reduction::None, rows.clamp(1, 65536) as usize);
        }
        if !self.distinct || self.limit == 0 {
            return (Reduction::None, 0);
        }
        if self.ordered_key(&steps[0][0]) {
            return (Reduction::Runs, 0);
        }
        let keys = self.key_limit(rows);
        let heads = keys.clamp(1, 65536);
        if self.slots.len() == 1 {
            let bitmap = bitmap_words(self.pack.term_count() as u64);
            let linked = heads.saturating_add(keys.saturating_mul(entry_words(1)));
            let payload = keys
                .saturating_sub(self.skip)
                .saturating_mul(self.row_words() as u64);
            if prefer_bits(bitmap.saturating_add(payload), linked) {
                return (Reduction::Bitmap, bitmap as usize);
            }
        }
        (Reduction::Table, heads as usize)
    }

    pub(super) fn payload(&self, mode: Reduction, rows: u64) -> u64 {
        let keys = self.key_limit(rows);
        let words = if mode == Reduction::Table {
            keys.saturating_mul(entry_words(self.slots.len() as u64))
        } else {
            keys.saturating_sub(self.skip)
                .saturating_mul(self.row_words() as u64)
        };
        words.saturating_mul(4)
    }
}

impl Execution<'_, '_> {
    pub(super) fn project(&self, env: &Env, row: &mut [u32]) {
        for (cell, slot) in row.iter_mut().zip(&self.task.slots) {
            *cell = slot.and_then(|i| env[i]).unwrap_or(NIL);
        }
    }

    pub(super) fn retain_key(&mut self, env: &Env) -> Run<bool> {
        self.memory.charge(1)?;
        self.memory.usage.distinct_probes += 1;
        let mut entry = [NIL; 65];
        let n = self.task.slots.len();
        self.project(env, &mut entry[1..]);
        let key = entry[1];
        let count = matches!(self.task.output, Output::Count(_));
        let bound = key != NIL;
        let mut index = 0;
        let seen = match self.plan.reduction {
            Reduction::Runs => self.last_key == Some(key),
            Reduction::Bitmap => {
                let id = if bound {
                    key as usize
                } else {
                    self.task.pack.term_count()
                };
                let cell = &mut self.memory.slots()[id / 32];
                let bit = 1u32 << (id % 32);
                let seen = *cell & bit == 0;
                *cell &= !bit;
                seen
            }
            Reduction::Table => {
                index = bucket(hash(entry[1..=n].iter().copied()), self.plan.heads);
                entry[0] = self.memory.data()[index];
                self.contains_key(entry[0], &entry[1..=n])?
            }
            Reduction::None => unreachable!("DISTINCT has no strategy"),
        };
        if !keep_key(count, bound, seen) {
            return Ok(false);
        }
        if self.plan.reduction == Reduction::Runs {
            self.last_key = Some(key);
        }
        if self.plan.reduction == Reduction::Table {
            // Keep skipped keys reachable for future duplicate checks.
            let pos = self.memory.data().len();
            self.memory.push(&entry[..=n])?;
            self.memory.slots()[index] = pos as u32;
        } else if !count && self.skip == 0 {
            self.memory.push(&entry[1..=n])?;
        }
        Ok(true)
    }

    fn contains_key(&mut self, mut next: u32, key: &[u32]) -> Run<bool> {
        while next != NIL {
            self.memory.charge(1)?;
            self.memory.usage.distinct_visits += 1;
            let start = next as usize;
            let cells = self.memory.data();
            if &cells[start + 1..start + 1 + key.len()] == key {
                return Ok(true);
            }
            next = cells[start];
        }
        Ok(false)
    }
}
