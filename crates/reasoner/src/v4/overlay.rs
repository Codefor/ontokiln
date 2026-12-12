//! Encoded request-local triples. The overlay wins ties in the default graph.
#[derive(Clone, Eq, PartialEq, Hash)]
pub(super) enum Encoded<T> {
    Stored(u32),
    External(T),
}

pub(super) trait Terms<T, E> {
    fn lookup(&self, term: &T) -> Option<u32>;
    fn read(&self, id: u32) -> Result<T, E>;
    fn copy(term: &T) -> T;
}

pub(super) fn internalize<T, E, D: Terms<T, E>>(dictionary: &D, term: &T) -> Encoded<T> {
    match dictionary.lookup(term) {
        Some(id) => Encoded::Stored(id),
        None => Encoded::External(D::copy(term)),
    }
}

pub(super) fn externalize<T, E, D: Terms<T, E>>(dictionary: &D, term: Encoded<T>) -> Result<T, E> {
    match term {
        Encoded::Stored(id) => dictionary.read(id),
        Encoded::External(value) => Ok(value),
    }
}

pub(super) trait Rows<T> {
    fn empty() -> Self;
    fn add(&mut self, row: [Encoded<T>; 3]);
    fn contains_row(&self, row: &[Encoded<T>; 3]) -> bool;
}

#[inline]
fn at<T>(row: &[T], index: usize) -> &T {
    &row[index]
}

pub(super) fn build<T, E, D: Terms<T, E>, S: Rows<T>>(dictionary: &D, added: &[[T; 3]]) -> S {
    let mut rows = S::empty();
    let mut i = 0;
    while i < added.len() {
        let row = &added[i];
        rows.add([
            internalize(dictionary, at(row, 0)),
            internalize(dictionary, at(row, 1)),
            internalize(dictionary, at(row, 2)),
        ]);
        i += 1;
    }
    rows
}

pub(super) trait Equal {
    fn same(left: &Self, right: &Self) -> bool;
}

fn agrees<T: Equal>(bound: &Option<Encoded<T>>, actual: &Encoded<T>) -> bool {
    match (bound, actual) {
        (None, _) => true,
        (Some(Encoded::Stored(id)), Encoded::Stored(found)) => *id == *found,
        (Some(Encoded::External(value)), Encoded::External(found)) => T::same(value, found),
        _ => false,
    }
}

pub(super) fn matches<T: Equal>(pattern: &[Option<Encoded<T>>; 3], row: &[Encoded<T>; 3]) -> bool {
    agrees(at(pattern, 0), at(row, 0))
        && agrees(at(pattern, 1), at(row, 1))
        && agrees(at(pattern, 2), at(row, 2))
}

pub(super) fn base<T, S: Rows<T>>(added: &S, row: [u32; 3]) -> Option<[Encoded<T>; 3]> {
    let triple = [
        Encoded::Stored(*at(&row, 0)),
        Encoded::Stored(*at(&row, 1)),
        Encoded::Stored(*at(&row, 2)),
    ];
    if added.contains_row(&triple) {
        None
    } else {
        Some(triple)
    }
}
