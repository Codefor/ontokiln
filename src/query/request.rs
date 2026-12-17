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

// The request owns the immutable view/overlay and the original bindings.
// Keep the expanded internal projection local to one evaluation.
pub(crate) trait Execution<Q, B, C, D, E> {
    fn prepare(&self) -> Result<Q, E>;
    fn has_bindings(&self) -> bool;
    fn select(query: &Q) -> bool;
    fn expose(&self, query: Q) -> Result<(Q, Option<C>), E>;
    fn terms(&self) -> Result<B, E>;
    fn execute(&self, query: Q, bindings: B) -> Result<D, E>;
    fn restrict(bytes: D, columns: C) -> Result<D, E>;
}

pub(crate) fn run<Q, B, C, D, E, A: Execution<Q, B, C, D, E>>(request: &A) -> Result<D, E> {
    let query = request.prepare()?;
    let (internal, columns) = if request.has_bindings() && A::select(&query) {
        request.expose(query)?
    } else {
        (query, None)
    };
    let bindings = request.terms()?;
    let bytes = request.execute(internal, bindings)?;
    match columns {
        Some(keep) => A::restrict(bytes, keep),
        None => Ok(bytes),
    }
}

pub(crate) trait Columns {
    fn has(&self, name: &str) -> bool;
}

impl Columns for Vec<String> {
    fn has(&self, name: &str) -> bool {
        self.iter().any(|column| column == name)
    }
}

pub(crate) fn derived_columns<C: Columns>(columns: &C) -> bool {
    columns.has("s") && columns.has("p") && columns.has("o")
}

// Scan the suffix immediately after '<'. A second '<' starts a new
// candidate, e.g. in 1<2&&$this=<urn:a>. The parser checks escapes.
pub(super) fn iri_end(tail: &[u8]) -> Option<usize> {
    let mut i = 0;
    while i < tail.len() {
        let byte = tail[i];
        if byte == b'>' {
            return Some(i);
        }
        if byte <= b' ' || matches!(byte, b'"' | b'<' | b'^' | b'`' | b'{' | b'|' | b'}') {
            return None;
        }
        i += 1;
    }
    None
}

pub(super) fn comment_end(byte: u8) -> bool {
    byte == b'\n' || byte == b'\r'
}
