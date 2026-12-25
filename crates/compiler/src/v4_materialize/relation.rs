//! Indexed relation used both for the full rule relation and each delta.
//! BucketStore isolates the collection contract from the rule algorithm.
use super::{bucket_key, candidates::Candidates, index_plan::Plan};
use ontokiln_pack::v4::Quad;
use std::collections::HashMap;
use std::hash::Hash;

pub(super) trait BucketStore<K> {
    fn empty() -> Self;
    fn append(&mut self, key: K, row: usize);
    fn lookup(&self, key: K) -> &[usize];
}

impl<K: Eq + Hash> super::buckets::Map<K> for HashMap<K, Vec<usize>> {
    #[inline]
    fn new_map() -> Self {
        Self::new()
    }

    #[inline]
    fn entry_or_default(&mut self, key: K) -> &mut Vec<usize> {
        self.entry(key).or_default()
    }

    #[inline]
    fn get_vec(&self, key: K) -> Option<&Vec<usize>> {
        self.get(&key)
    }
}

pub(super) struct IndexedRelation<S, P> {
    rows: Vec<Quad>,
    available: Plan,
    by_p: S,
    by_s: S,
    by_sp: P,
    by_po: P,
}

#[cfg(test)]
pub(super) type Relation =
    IndexedRelation<HashMap<u32, Vec<usize>>, HashMap<(u32, u32), Vec<usize>>>;

impl<S: BucketStore<u32>, P: BucketStore<(u32, u32)>> IndexedRelation<S, P> {
    pub(super) fn new() -> Self {
        Self {
            rows: Vec::new(),
            available: Plan::full(),
            by_p: S::empty(),
            by_s: S::empty(),
            by_sp: P::empty(),
            by_po: P::empty(),
        }
    }

    pub(super) fn rows(&self) -> &[Quad] {
        &self.rows
    }

    pub(super) fn len(&self) -> usize {
        self.rows.len()
    }

    #[inline]
    pub(super) fn predicate_count(&self, predicate: u32) -> usize {
        self.by_p.lookup(predicate).len()
    }

    pub(super) fn insert(&mut self, quad: Quad) {
        self.insert_with(quad, Plan::full());
    }

    pub(super) fn insert_with(&mut self, quad: Quad, plan: Plan) {
        let row = self.rows.len();
        self.rows.push(quad);
        let keys = bucket_key::for_row(quad);
        self.by_p.append(keys.predicate, row);
        self.available.retain(plan);
        if plan.subject {
            self.by_s.append(keys.subject, row);
        }
        if plan.sp {
            self.by_sp.append(keys.subject_predicate, row);
        }
        if plan.po {
            self.by_po.append(keys.predicate_object, row);
        }
    }

    pub(super) fn select<'a>(&'a self, key: bucket_key::Key) -> Candidates<'a> {
        use bucket_key::Key;
        let selected = match key {
            Key::All => None,
            Key::Predicate(p) => Some(self.by_p.lookup(p)),
            Key::Subject(s) => Some(self.by_s.lookup(s)),
            Key::SubjectPredicate(s, p) => Some(self.by_sp.lookup((s, p))),
            Key::PredicateObject(p, o) => Some(self.by_po.lookup((p, o))),
        };
        Candidates::new(&self.rows, selected)
    }

    pub(super) fn candidates(&self, [_, s, p, o]: [Option<u32>; 4]) -> Candidates<'_> {
        self.select(self.available.available(bucket_key::choose(s, p, o)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn real_buckets_preserve_duplicates_and_append_order() {
        use bucket_key::Key;
        let mut rel = Relation::new();
        let first = [0, 1, 2, 3];
        let second = [1, 1, 2, 4];
        let other = [0, 4, 2, 3];
        assert_eq!(rel.select(Key::Predicate(2)).count(), 0);
        assert_eq!(rel.select(Key::All).count(), 0);
        for q in [first, second, other, first] {
            rel.insert(q);
        }
        let list = |key| rel.select(key).copied().collect::<Vec<_>>();
        assert_eq!(list(Key::Subject(1)), [first, second, first]);
        assert_eq!(list(Key::Predicate(2)), [first, second, other, first]);
        assert_eq!(list(Key::SubjectPredicate(1, 2)), [first, second, first]);
        assert_eq!(list(Key::PredicateObject(2, 3)), [first, other, first]);
        assert!(list(Key::SubjectPredicate(2, 1)).is_empty());
        assert_eq!(list(Key::All), [first, second, other, first]);
    }
}
