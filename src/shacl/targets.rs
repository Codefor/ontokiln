//! Choose foci independently for each selected shape. All Pack lookups
//! use the distinct union of asserted and inferred data.
use ontokiln_pack::v4::View;

pub(crate) fn data_view() -> View {
    View::Closure
}

#[derive(Clone, Copy)]
pub(super) enum Kind {
    Class,
    Subjects,
    Objects,
    Custom,
}

pub(super) trait Graph<T, S, E> {
    fn node_shape(&self, s: &T) -> bool;
    fn property_shape(&self, s: &T) -> bool;
    fn targeted(&self, s: &T) -> bool;
    fn is_class(&self, s: &T) -> bool;
    fn nodes(&self, s: &T) -> S;
    fn keys(&self, s: &T, kind: Kind) -> Vec<T>;
    fn instances(&self, k: &T) -> Result<S, E>;
    fn subjects(&self, k: &T) -> Result<S, E>;
    fn objects(&self, k: &T) -> Result<S, E>;
    fn custom(&self, k: &T) -> Result<S, E>;
    fn union(nodes: &mut S, more: S);
    fn single(node: &T) -> S;
    fn missing() -> E;
}

fn expand<T, S, E, G: Graph<T, S, E>>(
    graph: &G,
    shape: &T,
    mut nodes: S,
    kind: Kind,
) -> Result<S, E> {
    let keys = graph.keys(shape, kind);
    let keys: &[T] = &keys;
    let mut i = 0;
    while i < keys.len() {
        let key = &keys[i];
        let more = match kind {
            Kind::Class => graph.instances(key),
            Kind::Subjects => graph.subjects(key),
            Kind::Objects => graph.objects(key),
            Kind::Custom => graph.custom(key),
        };
        match more {
            Ok(set) => G::union(&mut nodes, set),
            Err(error) => return Err(error),
        }
        i += 1;
    }
    Ok(nodes)
}

fn implicit<T, S, E, G: Graph<T, S, E>>(graph: &G, shape: &T, mut nodes: S) -> Result<S, E> {
    if graph.is_class(shape) {
        G::union(&mut nodes, graph.instances(shape)?);
    }
    Ok(nodes)
}

fn automatic<T, S, E, G: Graph<T, S, E>>(graph: &G, shape: &T) -> Result<S, E> {
    let nodes = expand(graph, shape, graph.nodes(shape), Kind::Class)?;
    let nodes = implicit(graph, shape, nodes)?;
    let nodes = expand(graph, shape, nodes, Kind::Subjects)?;
    let nodes = expand(graph, shape, nodes, Kind::Objects)?;
    expand(graph, shape, nodes, Kind::Custom)
}

pub(super) fn choose<T, S, E, G: Graph<T, S, E>>(
    graph: &G,
    shape: &T,
    focus: Option<&T>,
) -> Result<S, E> {
    if !graph.node_shape(shape) && !graph.property_shape(shape) && !graph.targeted(shape) {
        return Err(G::missing());
    }
    if let Some(node) = focus {
        return Ok(G::single(node));
    }
    automatic(graph, shape)
}

pub(crate) trait Inventory<S> {
    fn typed(&self, class: &str) -> S;
    fn subjects_of(&self, predicate: &str) -> S;
    fn merge(selected: &mut S, more: S);
}

pub(crate) fn discover<S, G: Inventory<S>>(graph: &G) -> S {
    let mut selected = graph.typed("NodeShape");
    G::merge(&mut selected, graph.typed("PropertyShape"));
    G::merge(&mut selected, graph.subjects_of("targetClass"));
    G::merge(&mut selected, graph.subjects_of("targetNode"));
    G::merge(&mut selected, graph.subjects_of("targetSubjectsOf"));
    G::merge(&mut selected, graph.subjects_of("targetObjectsOf"));
    G::merge(&mut selected, graph.subjects_of("target"));
    selected
}
