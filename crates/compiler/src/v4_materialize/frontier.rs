//! Frontier transition for semi-naive materialization. Collection adapters
//! expose iteration, membership and ordering, not the frontier algorithm.
use super::{
    index_plan::Plan,
    join::Output,
    relation::{BucketStore, IndexedRelation},
};
use crate::v4::PrepareCheck;
use anyhow::Result;
use hashbrown::{HashTable, hash_table::Entry};
use ontokiln_pack::v4::Quad;
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashSet, binary_heap::PeekMut, hash_set::IntoIter};
use std::hash::{BuildHasher, RandomState};

const FRONTIER_WINDOW: usize = 4096;

pub(super) trait FactSet<I>: Output {
    fn empty() -> Self;
    fn with_capacity(n: usize) -> Self;
    fn insert(&mut self, quad: Quad) -> bool;
    fn contains(&self, quad: Quad) -> bool;
    fn drain(self) -> I;
    fn next(rows: &mut I) -> Option<Quad>;
    fn sort(rows: Vec<Quad>) -> Vec<Quad>;
}

impl FactSet<IntoIter<Quad>> for HashSet<Quad> {
    #[inline]
    fn empty() -> Self {
        Self::new()
    }

    #[inline]
    fn with_capacity(n: usize) -> Self {
        Self::with_capacity(n)
    }

    #[inline]
    fn insert(&mut self, quad: Quad) -> bool {
        Self::insert(self, quad)
    }

    #[inline]
    fn contains(&self, quad: Quad) -> bool {
        Self::contains(self, &quad)
    }

    #[inline]
    fn drain(self) -> IntoIter<Quad> {
        self.into_iter()
    }

    #[inline]
    fn next(rows: &mut IntoIter<Quad>) -> Option<Quad> {
        rows.next()
    }

    fn sort(mut rows: Vec<Quad>) -> Vec<Quad> {
        rows.sort_unstable();
        rows
    }
}

/// Membership for the checked build, keyed by immutable rows of its full relation.
/// A new slot names the row appended immediately after the table update.
pub(super) struct KnownRows {
    table: HashTable<usize>,
    hasher: RandomState,
}

impl KnownRows {
    fn new(rows: usize) -> Self {
        Self {
            table: HashTable::with_capacity(rows),
            hasher: RandomState::new(),
        }
    }

    fn seed(&mut self, quad: Quad, rows: &[Quad]) -> bool {
        let hasher = &self.hasher;
        let entry = self.table.entry(
            hasher.hash_one(quad),
            |&id| rows[id] == quad,
            |&id| hasher.hash_one(rows[id]),
        );
        match entry {
            Entry::Occupied(_) => false,
            Entry::Vacant(entry) => {
                let position = rows.len();
                entry.insert(position);
                true
            }
        }
    }

    fn contains(&self, quad: Quad, rows: &[Quad]) -> bool {
        self.table
            .find(self.hasher.hash_one(quad), |&id| rows[id] == quad)
            .is_some()
    }

    fn insert(&mut self, quad: Quad, rows: &[Quad]) {
        let hasher = &self.hasher;
        let position = rows.len();
        self.table
            .insert_unique(hasher.hash_one(quad), position, |&id| {
                hasher.hash_one(rows[id])
            });
    }

    fn reserve(&mut self, rows: &[Quad], additional: usize, check: PrepareCheck<'_>) -> Result<()> {
        let Some(required) = rows.len().checked_add(additional) else {
            return Ok(());
        };
        if required <= self.table.capacity() {
            return Ok(());
        }
        let hasher = &self.hasher;
        let hash = |&id: &usize| hasher.hash_one(rows[id]);
        let mut replacement = HashTable::new();
        if replacement.try_reserve(required, hash).is_err() {
            return Ok(());
        }

        // Rehash through the same immutable rows in checked windows. Keep
        // the original table available until the replacement is complete.
        let mut position = 0;
        for chunk in rows.chunks(FRONTIER_WINDOW) {
            check()?;
            for &quad in chunk {
                replacement.insert_unique(hasher.hash_one(quad), position, hash);
                position += 1;
            }
        }
        check()?;
        self.table = replacement;
        Ok(())
    }
}

fn reserve_frontier(
    known: &mut KnownRows,
    rows: &[Quad],
    additional: usize,
    check: PrepareCheck<'_>,
) -> Result<()> {
    if additional > FRONTIER_WINDOW {
        check()?;
        known.reserve(rows, additional, check)?;
    }
    Ok(())
}

/// Build the initial fact set and the indexed relation together.
pub(super) fn seed<I, F: FactSet<I>, S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    rows: &[Quad],
) -> (F, IndexedRelation<S, P>) {
    seed_with(rows, Plan::full())
}

pub(super) fn seed_with<I, F: FactSet<I>, S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    rows: &[Quad],
    plan: Plan,
) -> (F, IndexedRelation<S, P>) {
    let mut known = F::with_capacity(rows.len());
    let mut all = IndexedRelation::new();
    let mut i = 0;
    while i < rows.len() {
        insert_seed(&mut known, &mut all, rows[i], plan);
        i += 1;
    }
    (known, all)
}

#[inline]
fn insert_seed<I, F: FactSet<I>, S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    known: &mut F,
    all: &mut IndexedRelation<S, P>,
    q: Quad,
    plan: Plan,
) {
    if known.insert(q) {
        all.insert_with(q, plan);
    }
}

pub(super) fn seed_checked<S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    rows: &[Quad],
    plan: Plan,
    check: PrepareCheck<'_>,
) -> Result<(KnownRows, IndexedRelation<S, P>)> {
    let mut known = KnownRows::new(rows.len());
    let mut all = IndexedRelation::new();
    for chunk in rows.chunks(FRONTIER_WINDOW) {
        check()?;
        for &quad in chunk {
            if known.seed(quad, all.rows()) {
                all.insert_with(quad, plan);
            }
        }
    }
    Ok((known, all))
}

/// Return the emitted facts not yet known, in canonical quad order.
fn novel<I, F: FactSet<I>>(known: &F, emitted: F) -> Vec<Quad> {
    let mut rows = F::drain(emitted);
    let mut new = Vec::new();
    while let Some(q) = F::next(&mut rows) {
        if !known.contains(q) {
            new.push(q);
        }
    }
    F::sort(new)
}

/// Extend the full relation and inference log, and make exactly the
/// newly inserted rows available to the next round.
fn install<I, F: FactSet<I>, S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    new: &[Quad],
    plan: Plan,
    known: &mut F,
    all: &mut IndexedRelation<S, P>,
    inferred: &mut Vec<Quad>,
) -> IndexedRelation<S, P> {
    let mut upcoming = IndexedRelation::new();
    let mut i = 0;
    while i < new.len() {
        let q = new[i];
        known.emit(q);
        all.insert_with(q, plan);
        upcoming.insert_with(q, plan);
        inferred.push(q);
        i += 1;
    }
    upcoming
}

pub(super) fn advance<I, F: FactSet<I>, S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    known: &mut F,
    all: &mut IndexedRelation<S, P>,
    inferred: &mut Vec<Quad>,
    emitted: F,
) -> Option<IndexedRelation<S, P>> {
    advance_with(known, all, inferred, emitted, Plan::full())
}

pub(super) fn advance_with<I, F: FactSet<I>, S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    known: &mut F,
    all: &mut IndexedRelation<S, P>,
    inferred: &mut Vec<Quad>,
    emitted: F,
    plan: Plan,
) -> Option<IndexedRelation<S, P>> {
    let new = novel(known, emitted);
    if new.is_empty() {
        return None;
    }
    Some(install(&new, plan, known, all, inferred))
}

fn novel_checked<I, F: FactSet<I>>(
    known: &KnownRows,
    existing: &[Quad],
    emitted: F,
    check: PrepareCheck<'_>,
) -> Result<Vec<Quad>> {
    let mut rows = F::drain(emitted);
    let mut new = Vec::new();
    for (i, row) in std::iter::from_fn(|| F::next(&mut rows)).enumerate() {
        if i.is_multiple_of(FRONTIER_WINDOW) {
            check()?;
        }
        if !known.contains(row, existing) {
            new.push(row);
        }
    }
    Ok(new)
}

fn install_checked<S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    rows: impl IntoIterator<Item = Quad>,
    plan: Plan,
    known: &mut KnownRows,
    all: &mut IndexedRelation<S, P>,
    inferred: &mut Vec<Quad>,
    check: PrepareCheck<'_>,
) -> Result<usize> {
    let first = all.len();
    for (i, q) in rows.into_iter().enumerate() {
        if i.is_multiple_of(FRONTIER_WINDOW) {
            check()?;
        }
        known.insert(q, all.rows());
        all.insert_with(q, plan);
        inferred.push(q);
    }
    Ok(first)
}

fn take_head(rows: &[Quad], heads: &mut BinaryHeap<Reverse<(Quad, usize, usize)>>) -> Option<Quad> {
    let mut head = heads.peek_mut()?;
    let Reverse((q, i, end)) = *head;
    let next = i + 1;
    if next < end {
        *head = Reverse((rows[next], next, end));
    } else {
        PeekMut::pop(head);
    }
    Some(q)
}

/// Append the sorted frontier and return its first row in the full relation.
/// The checked caller owns all mutated state and discards it on error.
pub(super) fn advance_checked<I, F: FactSet<I>, S: BucketStore<u32>, P: BucketStore<(u32, u32)>>(
    known: &mut KnownRows,
    all: &mut IndexedRelation<S, P>,
    inferred: &mut Vec<Quad>,
    emitted: F,
    plan: Plan,
    check: PrepareCheck<'_>,
) -> Result<Option<usize>> {
    let mut new = novel_checked(known, all.rows(), emitted, check)?;
    if new.is_empty() {
        return Ok(None);
    }
    reserve_frontier(known, all.rows(), new.len(), check)?;
    if new.len() <= FRONTIER_WINDOW {
        check()?;
        new.sort_unstable();
        return Ok(Some(install_checked(
            new, plan, known, all, inferred, check,
        )?));
    }
    let mut heads = BinaryHeap::new();
    let mut start = 0;
    for chunk in new.chunks_mut(FRONTIER_WINDOW) {
        check()?;
        chunk.sort_unstable();
        let end = start + chunk.len();
        heads.push(Reverse((chunk[0], start, end)));
        start = end;
    }
    let ordered = std::iter::from_fn(|| take_head(&new, &mut heads));
    Ok(Some(install_checked(
        ordered, plan, known, all, inferred, check,
    )?))
}

#[cfg(test)]
mod tests {
    use super::super::relation::Relation;
    use super::*;
    use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

    fn row(s: u32, p: u32) -> Quad {
        [s % 17, s, p, s / 13]
    }

    #[test]
    fn checked_seed_polls_before_the_next_window_and_preserves_first_occurrences() {
        let plan = Plan::full();
        let mut rows = (0..4096).map(|s| row(s, 1)).collect::<Vec<_>>();
        rows.push(rows[0]);
        let checks = AtomicUsize::new(0);
        let stopped: Result<(KnownRows, Relation)> = seed_checked(&rows, plan, &|| {
            anyhow::ensure!(checks.fetch_add(1, Relaxed) == 0, "stop seeding");
            Ok(())
        });
        assert_eq!(stopped.err().unwrap().to_string(), "stop seeding");
        assert_eq!(checks.load(Relaxed), 2);

        rows.push(row(4096, 2));
        let (known, all): (KnownRows, Relation) = seed_checked(&rows, plan, &|| Ok(())).unwrap();
        rows.remove(4096);
        assert!(all.candidates([None; 4]).eq(&rows));
        assert_eq!(known.table.len(), rows.len());
        assert!(rows.iter().all(|&quad| known.contains(quad, all.rows())));
    }

    #[test]
    fn checked_frontier_keeps_novel_facts_in_canonical_order_across_runs() {
        let plan = Plan::full();
        let initial = (0..19).map(|s| row(s, 1)).collect::<Vec<_>>();
        for count in [FRONTIER_WINDOW as u32, 2 * FRONTIER_WINDOW as u32 + 1] {
            let emitted = initial
                .iter()
                .copied()
                .chain((0..count).rev().map(|s| row(s, 2)))
                .collect::<HashSet<_>>();
            let (mut known, mut all): (KnownRows, Relation) =
                seed_checked(&initial, plan, &|| Ok(())).unwrap();
            let mut inferred = Vec::new();
            let mut expected = (0..count).map(|s| row(s, 2)).collect::<Vec<_>>();
            expected.sort_unstable();
            let first =
                advance_checked(&mut known, &mut all, &mut inferred, emitted, plan, &|| {
                    Ok(())
                })
                .unwrap()
                .unwrap();
            assert_eq!(inferred, expected);
            assert_eq!(first, initial.len());
            assert!(
                all.candidates([None, None, Some(2), None])
                    .suffix(first)
                    .eq(expected.iter())
            );
            assert!(
                all.candidates([None; 4])
                    .eq(initial.iter().chain(&expected))
            );
            assert_eq!(known.table.len(), initial.len() + expected.len());
            let repeated = initial
                .iter()
                .chain(&expected)
                .copied()
                .collect::<HashSet<_>>();
            assert!(
                advance_checked(&mut known, &mut all, &mut inferred, repeated, plan, &|| {
                    Ok(())
                })
                .unwrap()
                .is_none()
            );
            assert_eq!(inferred, expected);
        }
    }

    #[test]
    fn checked_frontier_polls_even_when_every_emitted_row_is_known() {
        let plan = Plan::full();
        let initial = (0..=4096).map(|s| row(s, 1)).collect::<Vec<_>>();
        let (mut known, mut all): (KnownRows, Relation) =
            seed_checked(&initial, plan, &|| Ok(())).unwrap();
        let mut inferred = Vec::new();
        let checks = AtomicUsize::new(0);
        let stop = || {
            anyhow::ensure!(checks.fetch_add(1, Relaxed) == 0, "stop filtering");
            Ok(())
        };
        let stopped = advance_checked(
            &mut known,
            &mut all,
            &mut inferred,
            initial.iter().copied().collect::<HashSet<_>>(),
            plan,
            &stop,
        );
        assert_eq!(stopped.err().unwrap().to_string(), "stop filtering");
        assert_eq!(all.len(), initial.len());
        assert!(inferred.is_empty());
    }

    #[test]
    fn checked_frontier_propagates_stop_during_installation() {
        let plan = Plan::full();
        let (mut known, mut all): (KnownRows, Relation) =
            seed_checked(&[], plan, &|| Ok(())).unwrap();
        let mut inferred = Vec::new();
        let emitted = (0..=FRONTIER_WINDOW as u32)
            .map(|s| row(s, 1))
            .collect::<HashSet<_>>();
        let checks = AtomicUsize::new(0);
        let stop = || {
            // Two scans, two reservation checks, two sorts, and one installation window.
            anyhow::ensure!(checks.fetch_add(1, Relaxed) < 7, "stop installing");
            Ok(())
        };
        let stopped = advance_checked(&mut known, &mut all, &mut inferred, emitted, plan, &stop);
        assert_eq!(stopped.err().unwrap().to_string(), "stop installing");
        assert_eq!(inferred.len(), FRONTIER_WINDOW);
        assert_eq!(all.len(), FRONTIER_WINDOW);
    }

    #[test]
    fn wide_frontier_reserves_between_checks() {
        let mut known = KnownRows::new(0);
        let check = || anyhow::bail!("stopped");
        reserve_frontier(&mut known, &[], FRONTIER_WINDOW, &check).unwrap();
        assert_eq!(known.table.capacity(), 0);
        assert_eq!(
            reserve_frontier(&mut known, &[], FRONTIER_WINDOW + 1, &check)
                .unwrap_err()
                .to_string(),
            "stopped"
        );
        assert_eq!(known.table.capacity(), 0);
        let checks = AtomicUsize::new(0);
        reserve_frontier(&mut known, &[], FRONTIER_WINDOW + 1, &|| {
            checks.fetch_add(1, Relaxed);
            Ok(())
        })
        .unwrap();
        assert_eq!(checks.load(Relaxed), 2);
        assert!(known.table.capacity() > FRONTIER_WINDOW);
    }

    #[test]
    fn stopped_rebuild_preserves_the_known_rows() {
        let rows = (0..=2 * FRONTIER_WINDOW as u32)
            .map(|s| row(s, 1))
            .collect::<Vec<_>>();
        let (mut known, all): (KnownRows, Relation) =
            seed_checked(&rows, Plan::full(), &|| Ok(())).unwrap();
        let additional = rows.len();
        let previous_capacity = known.table.capacity();
        assert!(rows.len() + additional > previous_capacity);

        let exact_fit = previous_capacity - rows.len();
        assert!(exact_fit > FRONTIER_WINDOW);
        let checks = AtomicUsize::new(0);
        reserve_frontier(&mut known, all.rows(), exact_fit, &|| {
            anyhow::ensure!(checks.fetch_add(1, Relaxed) == 0, "unneeded rebuild");
            Ok(())
        })
        .unwrap();
        assert_eq!(checks.load(Relaxed), 1);

        reserve_frontier(&mut known, all.rows(), usize::MAX, &|| Ok(())).unwrap();
        assert_eq!(known.table.capacity(), previous_capacity);

        // Stop at each of the three copy windows and before publication.
        for live_checks in 1..=4 {
            let checks = AtomicUsize::new(0);
            let check = || {
                anyhow::ensure!(
                    checks.fetch_add(1, Relaxed) < live_checks,
                    "stop rebuilding"
                );
                Ok(())
            };
            let error = reserve_frontier(&mut known, all.rows(), additional, &check).unwrap_err();
            assert_eq!(error.to_string(), "stop rebuilding");
            assert_eq!(known.table.capacity(), previous_capacity);
            assert!(rows.iter().all(|&quad| known.contains(quad, all.rows())));
        }

        reserve_frontier(&mut known, all.rows(), additional, &|| Ok(())).unwrap();
        assert!(known.table.capacity() >= rows.len() + additional);
        assert!(rows.iter().all(|&quad| known.contains(quad, all.rows())));
    }

    #[test]
    #[ignore = "Release benchmark for wide rule frontiers"]
    fn frontier_timing() {
        use std::time::{Duration, Instant};

        let mode = std::env::var("FRONTIER_MODE").unwrap();
        let timeout_ms = std::env::var("FRONTIER_TIMEOUT_MS")
            .unwrap()
            .parse::<u64>()
            .unwrap();
        let count = 500_000;
        let initial = (0..count).map(|s| row(s, 1)).collect::<Vec<_>>();
        let plan = Plan {
            subject: false,
            sp: false,
            po: false,
        };
        let (mut plain, mut known, mut all): (_, _, Relation) = if mode == "checked" {
            let (known, all) = seed_checked(&initial, plan, &|| Ok(())).unwrap();
            (HashSet::<Quad>::new(), known, all)
        } else {
            let (plain, all) = seed_with(&initial, plan);
            (plain, KnownRows::new(0), all)
        };
        let emitted = (0..count)
            .flat_map(|s| [row(s, 1), row(s, 2)])
            .collect::<HashSet<_>>();
        let mut inferred = Vec::new();
        let start = Instant::now();
        let check = || {
            anyhow::ensure!(
                timeout_ms == 0 || start.elapsed() < Duration::from_millis(timeout_ms),
                "deadline"
            );
            Ok(())
        };
        let mut copied_frontier = None;
        let outcome = check().and_then(|()| match mode.as_str() {
            "checked" => {
                advance_checked(&mut known, &mut all, &mut inferred, emitted, plan, &check)
            }
            "baseline" => {
                copied_frontier = advance_with(&mut plain, &mut all, &mut inferred, emitted, plan);
                check().map(|()| copied_frontier.as_ref().map(|_| initial.len()))
            }
            _ => panic!("FRONTIER_MODE must be baseline or checked"),
        });
        let elapsed_ms = start.elapsed().as_secs_f64() * 1000.0;
        if timeout_ms == 0 {
            let first = outcome.unwrap().unwrap();
            let mut expected = (0..count).map(|s| row(s, 2)).collect::<Vec<_>>();
            expected.sort_unstable();
            assert_eq!(inferred, expected);
            let frontier = match copied_frontier {
                Some(ref copied) => copied.candidates([None; 4]),
                None => all.candidates([None; 4]).suffix(first),
            };
            assert!(frontier.eq(expected.iter()));
            assert_eq!(plain.len() + known.table.len(), count as usize * 2);
            assert_eq!(all.len(), count as usize * 2);
        } else {
            assert_eq!(outcome.err().unwrap().to_string(), "deadline");
        }
        println!(
            "frontier {mode} {timeout_ms} {elapsed_ms:.3} installed={}",
            inferred.len()
        );
    }
}
