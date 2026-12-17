//! Decisions for composed constraints. The native SHACL engine handles
//! the remaining built-in constraints.
#[derive(Clone, Copy)]
pub(super) enum Logical {
    Any,
    All,
    ExactlyOne,
    None,
}

pub(super) fn failed(kind: Logical, total: usize, passed: usize) -> bool {
    match kind {
        Logical::Any => passed == 0,
        Logical::All => passed != total,
        Logical::ExactlyOne => passed != 1,
        Logical::None => passed != 0,
    }
}

pub(super) fn outside(minimum: bool, count: u64, bound: u64) -> bool {
    if minimum {
        count < bound
    } else {
        count > bound
    }
}

#[derive(Clone, Copy)]
pub(super) enum Form {
    Ask,
    Select,
}

pub(super) fn declaration(ask: usize, select: usize) -> Option<Form> {
    match (ask, select) {
        (1, 0) => Some(Form::Ask),
        (0, 1) => Some(Form::Select),
        _ => None,
    }
}

pub(super) fn violation(form: Form, boolean: Option<bool>, rows: usize) -> Option<bool> {
    match (form, boolean) {
        (Form::Ask, Some(value)) => Some(!value),
        (Form::Select, None) => Some(rows > 0),
        _ => None,
    }
}

pub(super) trait Check<T, E> {
    fn test(&mut self, node: &T) -> Result<bool, E>;
}

impl<T, E, F: FnMut(&T) -> Result<bool, E>> Check<T, E> for F {
    fn test(&mut self, node: &T) -> Result<bool, E> {
        self(node)
    }
}

pub(super) fn tally<T, E, F: Check<T, E>>(
    children: &[T],
    first: bool,
    mut check: F,
) -> Result<usize, E> {
    scan(children, first, &mut check)
}

// The caller keeps the updated context even when a child fails.
fn scan<T, E, F: Check<T, E>>(children: &[T], first: bool, check: &mut F) -> Result<usize, E> {
    let mut i = 0;
    let mut passed = 0;
    while i < children.len() {
        match check.test(&children[i]) {
            Ok(true) => {
                passed += 1;
                if first {
                    return Ok(passed);
                }
            }
            Ok(false) => (),
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok(passed)
}

// SHACL §4.7.3 requires failure propagation even when this value cannot
// contribute to the count. Visit every distinct sibling until an error.
pub(super) fn qualifies<T, E, F: Check<T, E>>(
    passed: bool,
    siblings: &[T],
    check: F,
) -> Result<bool, E> {
    match tally(siblings, false, check) {
        Err(error) => Err(error),
        Ok(shared) => Ok(passed && !failed(Logical::None, siblings.len(), shared)),
    }
}

// Each list position contributes independently, including a cached hit.
// An early true or false never masks a subsequent evaluation error.
pub(super) fn combine<T, E, F: Check<T, E>>(
    kind: Logical,
    children: &[T],
    check: &mut F,
) -> Result<bool, E> {
    match scan(children, false, check) {
        Err(error) => Err(error),
        Ok(passed) => Ok(!failed(kind, children.len(), passed)),
    }
}
