//! Policies shared by the different AST slots. A supplied VALUES table
//! replaces the placeholder once. Only the template contains syntax.
pub(super) enum Slot {
    Term,
    Subject,
    Iri,
}

pub(super) fn accepts(slot: Slot, literal: bool) -> bool {
    match slot {
        Slot::Term => true,
        Slot::Subject | Slot::Iri => !literal,
    }
}

pub(super) fn literal_valid(language: bool, datatype: bool) -> bool {
    !(language && datatype)
}

pub(super) fn consumed(used: usize, supplied: usize) -> bool {
    used == supplied
}

pub(super) fn table_valid<T>(width: usize, distinct: usize, unique: bool, rows: &[Vec<T>]) -> bool {
    if width == 0 || distinct != width || !unique {
        return false;
    }
    let mut i = 0;
    while i < rows.len() {
        if rows[i].len() != width {
            return false;
        }
        i += 1;
    }
    true
}

pub(super) trait Values<D, T, E> {
    fn empty(slot: &D) -> bool;
    fn conflict() -> E;
    fn parse(table: &T) -> Result<D, E>;
    fn template(&mut self, slot: D) -> Result<D, E>;
}

pub(super) fn fill<D, T, E, B: Values<D, T, E>>(
    binder: &mut B,
    slot: D,
    table: Option<&T>,
) -> Result<D, E> {
    match table {
        None => binder.template(slot),
        Some(t) => {
            if !B::empty(&slot) {
                return Err(B::conflict());
            }
            B::parse(t)
        }
    }
}
