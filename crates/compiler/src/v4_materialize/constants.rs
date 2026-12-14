//! Collect only missing constants from the same normalized tokens as lowering.
//! Iterate over borrowed atoms, without allocating a second rule program.
use super::rule_ir::Token;

pub(super) trait Rows<K> {
    fn next_row(&mut self) -> Option<[Token<K>; 4]>;
}

impl<K, I: Iterator<Item = [Token<K>; 4]>> Rows<K> for I {
    fn next_row(&mut self) -> Option<[Token<K>; 4]> {
        self.next()
    }
}

pub(super) trait Dictionary<K> {
    fn known(&self, key: K) -> bool;
    fn insert(&mut self, key: K);
}

fn consider<K: Copy, D: Dictionary<K>>(cell: &Token<K>, dict: &mut D) {
    let Token::Constant(key) = cell else {
        return;
    };
    if !dict.known(*key) {
        dict.insert(*key);
    }
}

pub(super) fn collect<K: Copy, I: Rows<K>, D: Dictionary<K>>(mut rows: I, mut dict: D) -> D {
    while let Some(atom) = rows.next_row() {
        let mut i = 0;
        while i < 4 {
            consider(&atom[i], &mut dict);
            i += 1;
        }
    }
    dict
}
