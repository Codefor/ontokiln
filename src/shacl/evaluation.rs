//! Boundaries of the native engine and the two SPARQL constraint forms.
use super::constraints::{Form, violation};

pub(super) trait Core<R, E> {
    fn validate(self, focus: &str) -> Result<Vec<R>, E>;
}

impl<R, E, F: FnOnce(&str) -> Result<Vec<R>, E>> Core<R, E> for F {
    fn validate(self, focus: &str) -> Result<Vec<R>, E> {
        self(focus)
    }
}

pub(super) fn native<R, E, C: Core<R, E>>(
    closed: bool,
    components: bool,
    properties: bool,
    focus: &str,
    runner: C,
) -> Result<Vec<R>, E> {
    if closed || components || properties {
        runner.validate(focus)
    } else {
        Ok(Vec::new())
    }
}

pub(super) trait Bindings {
    fn set(&mut self, key: &str, value: &str);
}

pub(super) fn scope<B: Bindings>(bindings: &mut B, focus: &str, shape: &str) {
    bindings.set("this", focus);
    bindings.set("currentShape", shape);
}

pub(super) trait Queries<B, R, E> {
    fn select(&self, query: &str, focus: &str) -> Result<usize, E>;
    fn direct_report(&self) -> R;
    fn query(&self, text: &str, bindings: &B) -> Result<(Option<bool>, usize), E>;
    fn invalid(form: Form) -> E;
    fn report(&self, component: &str, value: &str) -> R;
}

pub(super) fn direct<B, R, E, Q: Queries<B, R, E>>(
    api: &Q,
    text: &str,
    focus: &str,
) -> Result<Vec<R>, E> {
    let mut rows = api.select(text, focus)?;
    let mut reports = Vec::new();
    while rows > 0 {
        reports.push(api.direct_report());
        rows -= 1;
    }
    Ok(reports)
}

pub(super) fn check<B: Bindings, R, E, Q: Queries<B, R, E>>(
    api: &Q,
    bindings: &mut B,
    form: Form,
    text: &str,
    component: &str,
    node: &str,
) -> Result<Option<R>, E> {
    bindings.set("value", node);
    let (boolean, rows) = api.query(text, bindings)?;
    match violation(form, boolean, rows) {
        None => Err(Q::invalid(form)),
        Some(true) => Ok(Some(api.report(component, node))),
        Some(false) => Ok(None),
    }
}

pub(super) trait Parameter<T, E>: Sized {
    fn with_term(&self, name: &str, term: &T) -> Result<Self, E>;
    fn overflow() -> E;
}

pub(super) fn product<T, E, B: Parameter<T, E>>(
    current: &[B],
    name: &str,
    terms: &[T],
    limit: usize,
) -> Result<Vec<B>, E> {
    let mut output = Vec::new();
    let mut i = 0;
    while i < current.len() {
        output = extend(output, &current[i], name, terms, limit)?;
        i += 1;
    }
    Ok(output)
}

fn extend<T, E, B: Parameter<T, E>>(
    mut output: Vec<B>,
    row: &B,
    name: &str,
    terms: &[T],
    limit: usize,
) -> Result<Vec<B>, E> {
    let mut j = 0;
    while j < terms.len() {
        if output.len() >= limit {
            return Err(B::overflow());
        }
        match row.with_term(name, &terms[j]) {
            Ok(next) => output.push(next),
            Err(error) => return Err(error),
        }
        j += 1;
    }
    Ok(output)
}

pub(super) trait Solution<T, R, E> {
    fn failed(row: &T) -> bool;
    fn failure() -> E;
    fn render(&self, row: &T) -> R;
}

// Direct constraints with projected result fields must retain the bindings
// until after each report is assembled. Never publish a partial batch.
pub(super) fn solutions<T, R, E, A: Solution<T, R, E>>(api: &A, rows: &[T]) -> Result<Vec<R>, E> {
    let mut reports = Vec::new();
    let mut i = 0;
    while i < rows.len() {
        if A::failed(&rows[i]) {
            return Err(A::failure());
        }
        reports.push(api.render(&rows[i]));
        i += 1;
    }
    Ok(reports)
}
