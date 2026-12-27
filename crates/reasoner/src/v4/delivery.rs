//! Translate Dataset patterns to physical scans without collecting query results.
use super::{
    dataset_route::{self, Route, Scope},
    overlay::{self, Encoded},
};

pub(super) trait Names {
    fn insert_graph(&mut self, graph: u32);
}

pub(super) fn register<S: Names>(
    asserted: &mut S,
    inferred: &mut S,
    graph: u32,
    explicit: bool,
    default: u32,
) {
    if graph != default {
        if explicit {
            asserted.insert_graph(graph);
        } else {
            inferred.insert_graph(graph);
        }
    }
}

/// Narrow a fixed graph probe before the general route checks membership.
pub(super) fn matching_graph<'a, T>(names: &'a [u32], graph: &Encoded<T>) -> &'a [u32] {
    let Encoded::Stored(id) = graph else {
        return &[];
    };
    match names.binary_search(id) {
        Ok(index) => &names[index..index + 1],
        Err(_) => &[],
    }
}

pub(super) fn listed<T>(names: &[u32], graph: &Encoded<T>) -> bool {
    let Encoded::Stored(id) = graph else {
        return false;
    };
    let mut i = 0;
    while i < names.len() {
        if names[i] == *id {
            return true;
        }
        i += 1;
    }
    false
}

fn bound<T>(term: Option<&Encoded<T>>) -> Option<Option<u32>> {
    match term {
        None => Some(None),
        Some(Encoded::Stored(id)) => Some(Some(*id)),
        Some(Encoded::External(_)) => None,
    }
}

fn scope<T>(names: &[u32], graph: Option<Option<&Encoded<T>>>, packed: bool) -> Scope {
    match graph {
        Some(None) => Scope::DefaultGraph,
        None => Scope::AllNamed,
        Some(Some(g)) => match g {
            Encoded::Stored(id) => Scope::Named(*id, packed && listed(names, g)),
            Encoded::External(_) => Scope::AbsentNamed,
        },
    }
}

pub(super) enum Scan {
    Empty,
    Added,
    Union([Option<u32>; 3]),
    Named([Option<u32>; 3], Option<u32>),
}

pub(super) fn plan<T>(
    names: &[u32],
    subject: Option<&Encoded<T>>,
    predicate: Option<&Encoded<T>>,
    object: Option<&Encoded<T>>,
    graph: Option<Option<&Encoded<T>>>,
) -> Scan {
    let (Some(s), Some(p), Some(o)) = (bound(subject), bound(predicate), bound(object)) else {
        return match dataset_route::route(scope(names, graph, false), false) {
            Route::OverlayOnly => Scan::Added,
            _ => Scan::Empty,
        };
    };
    match dataset_route::route(scope(names, graph, true), true) {
        Route::DefaultUnion => Scan::Union([s, p, o]),
        Route::OneNamed(id) => Scan::Named([s, p, o], Some(id)),
        Route::AllNamed => Scan::Named([s, p, o], None),
        _ => Scan::Empty,
    }
}

pub(super) fn project<T>(row: &[u32; 4], default: u32) -> Option<([Encoded<T>; 3], Encoded<T>)> {
    let row: &[u32] = row;
    let graph = row[0];
    if graph == default {
        return None;
    }
    Some((
        [
            Encoded::Stored(row[1]),
            Encoded::Stored(row[2]),
            Encoded::Stored(row[3]),
        ],
        Encoded::Stored(graph),
    ))
}

pub(super) fn names_for<'a>(
    view: ontokiln_pack::v4::View,
    asserted: &'a [u32],
    inferred: &'a [u32],
    closure: &'a [u32],
) -> &'a [u32] {
    use ontokiln_pack::v4::View;
    match view {
        View::Asserted => asserted,
        View::Inferred => inferred,
        View::Closure => closure,
    }
}

// Preserve lazy Pack scans. The two iterator types are independent so the
// request's overlay can be chained without an additional allocation.
pub(super) trait Streams<A, R> {
    fn empty() -> R;
    fn added(extra: A) -> R;
    fn union(&self, keys: [Option<u32>; 3], view: ontokiln_pack::v4::View, extra: A) -> R;
    fn named(&self, keys: [Option<u32>; 3], graph: Option<u32>, view: ontokiln_pack::v4::View)
    -> R;
}

pub(super) fn dispatch<A, R, D: Streams<A, R>>(
    dataset: &D,
    scan: Scan,
    view: ontokiln_pack::v4::View,
    extra: A,
) -> R {
    match scan {
        Scan::Empty => D::empty(),
        Scan::Added => D::added(extra),
        Scan::Union(keys) => dataset.union(keys, view, extra),
        Scan::Named(keys, graph) => dataset.named(keys, graph, view),
    }
}

// Keep the pulls lazy. The loops stop at the first visible row, retaining
// the underlying iterator for the caller's next request.
pub(super) fn next_named<T>(
    source: &mut impl Iterator<Item = (usize, [u32; 4])>,
    default: u32,
) -> Option<([Encoded<T>; 3], Encoded<T>)> {
    loop {
        match source.next() {
            Some((_, quad)) => {
                if let Some(named) = project(&quad, default) {
                    return Some(named);
                }
            }
            None => return None,
        }
    }
}

pub(super) fn next_added<T: overlay::Equal, R: std::borrow::Borrow<[Encoded<T>; 3]>>(
    source: &mut impl Iterator<Item = R>,
    pattern: &[Option<Encoded<T>>; 3],
) -> Option<R> {
    loop {
        match source.next() {
            Some(row) => {
                if overlay::matches(pattern, row.borrow()) {
                    return Some(row);
                }
            }
            None => return None,
        }
    }
}

fn next_base<T, S: overlay::Rows<T>>(
    source: &mut impl Iterator<Item = [u32; 3]>,
    overlay: &S,
) -> Option<[Encoded<T>; 3]> {
    loop {
        match source.next() {
            Some(row) => {
                if let Some(visible) = overlay::base(overlay, row) {
                    return Some(visible);
                }
            }
            None => return None,
        }
    }
}

pub(super) fn next_union<T, S: overlay::Rows<T>, I: Iterator<Item = [u32; 3]>>(
    packed: &mut Option<I>,
    overlay: &S,
    extra: &mut impl Iterator<Item = [Encoded<T>; 3]>,
) -> Option<[Encoded<T>; 3]> {
    if let Some(source) = packed {
        if let Some(visible) = next_base(source, overlay) {
            return Some(visible);
        }
        // Do not poll an exhausted Pack again, even for a non-fused iterator.
        *packed = None;
    }
    extra.next()
}
