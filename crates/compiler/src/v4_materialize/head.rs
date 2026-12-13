//! Evaluate the completed body binding and instantiate its RDF head.
use super::{
    binding::{Cell, atom_pattern},
    filters,
};
use ontokiln_pack::v4::{DEFAULT_GRAPH, Quad};

// Keep the cross-crate constant tied to the scalar used by the proof.
const _: () = assert!(DEFAULT_GRAPH == u32::MAX);

pub(super) enum Decision {
    Skip,
    Emit(Quad),
    UnboundFilter,
    UnboundHead,
    DefaultInTerm,
    InvalidKind,
}

#[inline]
fn instantiate(
    graph: Option<u32>,
    subject: Option<u32>,
    predicate: Option<u32>,
    object: Option<u32>,
    kinds: &[u8],
) -> Decision {
    let Some(g) = graph else {
        return Decision::UnboundHead;
    };
    let Some(s) = subject else {
        return Decision::UnboundHead;
    };
    let Some(p) = predicate else {
        return Decision::UnboundHead;
    };
    let Some(o) = object else {
        return Decision::UnboundHead;
    };
    if s == u32::MAX || p == u32::MAX || o == u32::MAX {
        return Decision::DefaultInTerm;
    }
    if !filters::holds(filters::Check::Resource, filters::kind_at(kinds, s))
        || filters::kind_at(kinds, p) != b'I'
        || (g != u32::MAX && !filters::holds(filters::Check::Resource, filters::kind_at(kinds, g)))
    {
        return Decision::InvalidKind;
    }
    Decision::Emit([g, s, p, o])
}

#[inline]
pub(super) fn evaluate(
    head: &[Cell; 4],
    checks: &[(filters::Check, usize)],
    env: &[Option<u32>],
    kinds: &[u8],
) -> Decision {
    match filters::evaluate(checks, env, kinds) {
        filters::Decision::Accept => {}
        filters::Decision::Reject => return Decision::Skip,
        filters::Decision::Unbound => return Decision::UnboundFilter,
    }
    let bound = atom_pattern(head, env);
    instantiate(bound[0], bound[1], bound[2], bound[3], kinds)
}
