//! Streaming ID assignment. The sorted input owns the canonical spellings,
//! so each new spelling can move straight into the Pack dictionary.
pub(super) trait Items<T> {
    fn take_next(&mut self) -> Option<T>;
}

impl<T> Items<T> for std::vec::IntoIter<T> {
    fn take_next(&mut self) -> Option<T> {
        self.next()
    }
}

pub(super) struct Word<T> {
    pub text: T,
    pub document: usize,
    pub local: u32,
    pub tag: u8,
}

pub(super) trait Table<T> {
    fn last_is(&self, text: &T) -> bool;
    fn append(&mut self, text: T, tag: u8);
    fn write(&mut self, document: usize, local: u32, id: u32);
}

pub(super) fn allocate<T, I: Items<Word<T>>, D: Table<T>>(mut words: I, mut table: D) -> Option<D> {
    let mut size = 0_u32;
    while let Some(word) = words.take_next() {
        if !table.last_is(&word.text) {
            // The sentinel must not be assigned and the final length must
            // be strictly below u32::MAX, including after the last append.
            if size == u32::MAX - 1 {
                return None;
            }
            table.append(word.text, word.tag);
            size += 1;
        }
        table.write(word.document, word.local, size - 1);
    }
    Some(table)
}

pub(super) trait Columns<Q> {
    fn repeat(&mut self, document: u32, count: usize);
    fn extend(&mut self, rows: Vec<Q>);
}

pub(super) fn flatten<Q, I: Items<(Vec<Q>, u32)>, C: Columns<Q>>(
    mut documents: I,
    mut columns: C,
) -> C {
    while let Some((rows, document)) = documents.take_next() {
        columns.repeat(document, rows.len());
        columns.extend(rows);
    }
    columns
}

pub(super) trait Local<T> {
    fn len(&self) -> usize;
    fn get(&self, text: &T) -> Option<u32>;
    fn get_or_insert(&mut self, text: T, id: u32) -> u32;
}

pub(super) fn intern<T, M: Local<T>>(map: &mut M, term: T) -> Option<u32> {
    let next = map.len();
    if next >= u32::MAX as usize {
        map.get(&term)
    } else {
        Some(map.get_or_insert(term, next as u32))
    }
}

/// Fresh sources have one ID per occurrence. An asserted Pack has already
/// grouped the IDs, so use both adjacent boundaries of that physical row.
#[inline]
pub(super) fn interval(offsets: &[u64], row: usize) -> (usize, usize) {
    if offsets.is_empty() {
        (row, row + 1)
    } else {
        (offsets[row] as usize, offsets[row + 1] as usize)
    }
}
