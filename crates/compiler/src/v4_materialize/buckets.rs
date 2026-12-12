//! Row-list semantics above the standard map primitives. A missing key
//! reads as an empty slice. Appending preserves order, even for equal rows.
use super::relation::BucketStore;

pub(super) trait Map<K> {
    fn new_map() -> Self;
    fn entry_or_default(&mut self, key: K) -> &mut Vec<usize>;
    fn get_vec(&self, key: K) -> Option<&Vec<usize>>;
}

impl<K, M: Map<K>> BucketStore<K> for M {
    #[inline]
    fn empty() -> Self {
        M::new_map()
    }

    #[inline]
    fn append(&mut self, key: K, row: usize) {
        self.entry_or_default(key).push(row);
    }

    #[inline]
    fn lookup(&self, key: K) -> &[usize] {
        match self.get_vec(key) {
            Some(ids) => ids,
            None => &[],
        }
    }
}
