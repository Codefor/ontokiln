//! Read-only query families and public SELECT result projection.
pub(super) enum Mode {
    Public,
    SelectOnly,
    Derived,
}

pub(super) enum Kind {
    Select,
    Ask,
    Construct,
    Describe,
}

pub(super) fn accepted(mode: Mode, kind: Kind, dataset: bool) -> bool {
    if dataset {
        return false;
    }
    match kind {
        Kind::Select => true,
        Kind::Ask => matches!(mode, Mode::Public),
        Kind::Construct => matches!(mode, Mode::Derived),
        Kind::Describe => false,
    }
}

pub(super) trait Lexeme<S: ?Sized> {
    fn keyword(&self) -> bool;
    fn qualified(&self, source: &S) -> bool;
}

pub(super) fn local_tokens<S: ?Sized, T: Lexeme<S>>(source: &S, tokens: &[T]) -> bool {
    let mut i = 0;
    while i < tokens.len() {
        let token = &tokens[i];
        if token.keyword() && !token.qualified(source) {
            return false;
        }
        i += 1;
    }
    true
}

pub(crate) trait Row<K, E> {
    fn restrict(&mut self, keep: &K) -> Result<(), E>;
}

pub(crate) fn project<K, E, R: Row<K, E>>(rows: &mut [R], keep: &K) -> Result<(), E> {
    let mut i = 0;
    while i < rows.len() {
        rows[i].restrict(keep)?;
        i += 1;
    }
    Ok(())
}
