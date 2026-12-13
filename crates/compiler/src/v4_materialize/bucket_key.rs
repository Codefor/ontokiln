//! Pure key selection for the materializer's relation buckets.
use ontokiln_pack::v4::Quad;

pub(super) enum Key {
    All,
    Predicate(u32),
    Subject(u32),
    SubjectPredicate(u32, u32),
    PredicateObject(u32, u32),
}

pub(super) struct Keys {
    pub(super) predicate: u32,
    pub(super) subject: u32,
    pub(super) subject_predicate: (u32, u32),
    pub(super) predicate_object: (u32, u32),
}

#[inline]
pub(super) fn for_row(quad: Quad) -> Keys {
    Keys {
        predicate: quad[2],
        subject: quad[1],
        subject_predicate: (quad[1], quad[2]),
        predicate_object: (quad[2], quad[3]),
    }
}

#[inline]
pub(super) fn choose(s: Option<u32>, p: Option<u32>, o: Option<u32>) -> Key {
    match (s, p, o) {
        (Some(s), Some(p), _) => Key::SubjectPredicate(s, p),
        (_, Some(p), Some(o)) => Key::PredicateObject(p, o),
        (_, Some(p), _) => Key::Predicate(p),
        (Some(s), _, _) => Key::Subject(s),
        _ => Key::All,
    }
}
