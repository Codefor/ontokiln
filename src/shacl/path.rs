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
    fn get_path(&self, key: &T) -> Result<Node<T>, E>;
    fn copy(key: &T) -> T;
    fn limit() -> E;
    fn join(before: &str, between: &str, after: &str, children: Vec<T>) -> T;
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
    match graph.get_path(key)? {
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
