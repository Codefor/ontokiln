//! Recursive path lowering. All children of an expression see the same
//! remaining depth. Errors are reported in the original RDF list order.
pub(super) enum Op {
    Inverse,
    Star,
    Plus,
    Optional,
    Alternative,
    Sequence,
}

pub(super) enum Node<T> {
    Iri,
    Apply(Op, Vec<T>),
}

pub(super) trait Graph<T, E> {
    fn iri(key: &T) -> bool;
    fn first(&self, key: &T, local: &str) -> Option<T>;
    fn list(&self, head: &T) -> Result<Vec<T>, E>;
    fn single(child: T) -> Vec<T>;
    fn copy(key: &T) -> T;
    fn limit() -> E;
    fn join(before: &str, between: &str, after: &str, children: Vec<T>) -> T;
}

pub(super) fn resolve<T, E, G: Graph<T, E>>(graph: &G, key: &T) -> Result<Node<T>, E> {
    if G::iri(key) {
        return Ok(Node::Iri);
    }
    if let Some(child) = graph.first(key, "inversePath") {
        return Ok(Node::Apply(Op::Inverse, G::single(child)));
    }
    if let Some(child) = graph.first(key, "zeroOrMorePath") {
        return Ok(Node::Apply(Op::Star, G::single(child)));
    }
    if let Some(child) = graph.first(key, "oneOrMorePath") {
        return Ok(Node::Apply(Op::Plus, G::single(child)));
    }
    if let Some(child) = graph.first(key, "zeroOrOnePath") {
        return Ok(Node::Apply(Op::Optional, G::single(child)));
    }
    if let Some(head) = graph.first(key, "alternativePath") {
        return Ok(Node::Apply(Op::Alternative, graph.list(&head)?));
    }
    Ok(Node::Apply(Op::Sequence, graph.list(key)?))
}

fn format<T, E, G: Graph<T, E>>(op: Op, children: Vec<T>) -> T {
    match op {
        Op::Inverse => G::join("^(", "", ")", children),
        Op::Star => G::join("(", "", ")*", children),
        Op::Plus => G::join("(", "", ")+", children),
        Op::Optional => G::join("(", "", ")?", children),
        Op::Alternative => G::join("(", "|", ")", children),
        Op::Sequence => G::join("(", "/", ")", children),
    }
}

pub(super) fn render<T, E, G: Graph<T, E>>(graph: &G, key: &T, fuel: usize) -> Result<T, E> {
    if fuel == 0 {
        return Err(G::limit());
    }
    match resolve(graph, key)? {
        Node::Iri => Ok(G::copy(key)),
        Node::Apply(op, children) => {
            let keys: &[T] = &children;
            let mut parts = Vec::new();
            let mut i = 0;
            while i < keys.len() {
                match render(graph, &keys[i], fuel - 1) {
                    Ok(s) => parts.push(s),
                    Err(error) => return Err(error),
                }
                i += 1;
            }
            Ok(format::<T, E, G>(op, parts))
        }
    }
}
