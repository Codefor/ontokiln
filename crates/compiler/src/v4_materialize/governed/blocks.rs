//! K25. Within one mandatory first match, a projection fixed by that
//! match cannot change. Nested joins finish before the match is undone.
//! Store its surviving copies as one block, without merging distinct roots.
use super::{Cell, Env, Execution, NIL, Output, Run, Step, Task};

// At most 64 columns, and at most u32::MAX physical roots.
fn block_bytes(columns: u64, roots: u64) -> u64 {
    4 * (columns + 2) * roots
}

fn prefer_blocks(stable: bool, bytes: u64, flat: u64) -> bool {
    stable && bytes < flat
}

impl Task<'_> {
    pub(super) fn block_payload(&self, first: &Step, flat: u64) -> Option<u64> {
        if self.distinct || !matches!(self.output, Output::Select(_)) {
            return None;
        }
        let root = &self.program[0].body[first.atom];
        // A missing slot is always unbound. A later OPTIONAL variable
        // has a slot and must not be treated as missing.
        let stable = self.slots.iter().flatten().all(|slot| {
            root.iter()
                .any(|cell| matches!(cell, Cell::Var(v) if v == slot))
        });
        let bytes = block_bytes(
            self.slots.len() as u64,
            first.physical_width.min(self.limit),
        );
        prefer_blocks(stable, bytes, flat).then_some(bytes)
    }
}

fn copies(before: u64, after: u64) -> u64 {
    after - before
}

fn low(n: u64) -> u64 {
    n % 4_294_967_296
}
fn high(n: u64) -> u64 {
    n / 4_294_967_296
}
pub(super) fn repeats(lo: u64, hi: u64) -> u64 {
    lo + hi * 4_294_967_296
}

pub(super) fn decode(block: &[u32]) -> (&[u32], u64) {
    let count = repeats(u64::from(block[0]), u64::from(block[1]));
    (&block[2..], count)
}

impl Execution<'_, '_> {
    pub(super) fn finish_block(&mut self, before: u64, env: &Env) -> Run<()> {
        let n = copies(before, self.count);
        if n == 0 {
            return Ok(());
        }
        let mut row = [NIL; 66];
        row[0] = low(n) as u32;
        row[1] = high(n) as u32;
        self.project(env, &mut row[2..]);
        self.memory.push(&row[..2 + self.task.slots.len()])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn count_words_round_trip() {
        for n in [0, 1, 1 << 32, (1 << 32) + 3, u64::MAX] {
            assert_eq!(repeats(low(n) as u32 as u64, high(n) as u32 as u64), n);
        }
    }
}
