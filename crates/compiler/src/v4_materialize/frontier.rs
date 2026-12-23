//! Frontier transition for semi-naive materialization. Collection adapters
//! expose iteration, membership and ordering, not the frontier algorithm.
use super::{
    index_plan::Plan,
    join::Output,
    relation::{BucketStore, IndexedRelation},
};
use ontokiln_pack::v4::Quad;
use std::collections::{HashSet, hash_set::IntoIter};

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
        let q = rows[i];
        if known.insert(q) {
            all.insert_with(q, plan);
        }
        i += 1;
    }
    (known, all)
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
