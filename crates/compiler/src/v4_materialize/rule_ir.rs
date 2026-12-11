//! Transport atoms from the public Rule IR to the evaluator's physical GSPO cells.
//! The caller supplies RDF constants already parsed/canonicalized by the codec.

use super::{binding::Cell, slot_plan};

pub(super) fn frame<K: Copy>(terms: &[K], default: K) -> Option<[K; 4]> {
    match terms.len() {
        3 => Some([default, terms[0], terms[1], terms[2]]),
        4 => Some([terms[0], terms[1], terms[2], terms[3]]),
        _ => None,
    }
}

#[derive(Clone, Copy)]
pub(super) enum Place {
    Graph,
    Subject,
    Predicate,
    Object,
}

pub(super) fn allows_default(place: Place) -> bool {
    matches!(place, Place::Graph)
}

pub(super) fn allows_constant(place: Place, kind: u8) -> bool {
    match place {
        Place::Graph | Place::Subject => kind != b'L',
        Place::Predicate => kind == b'I',
        Place::Object => true,
    }
}

#[derive(Clone, Copy)]
pub(super) enum Token<K> {
    Default,
    Variable(K),
    Constant(K),
}

pub(super) trait Vocabulary<K> {
    fn id(&self, key: K) -> Option<u32>;
}

impl Vocabulary<&str> for std::collections::HashMap<&str, u32> {
    fn id(&self, key: &str) -> Option<u32> {
        self.get(key).copied()
    }
}

#[expect(
    clippy::manual_map,
    reason = "Keep the Option match transparent to the pinned extractor"
)]
fn encode_cell<K: Copy, Eq: slot_plan::Equality<K>, D: Vocabulary<K>>(
    dictionary: &D,
    slots: &[K],
    token: Token<K>,
    default: u32,
) -> Option<Cell> {
    match token {
        Token::Default => Some(Cell::Fixed(default)),
        Token::Variable(name) => match slot_plan::find::<K, Eq>(slots, name) {
            Some(slot) => Some(Cell::Var(slot)),
            None => None,
        },
        Token::Constant(key) => match dictionary.id(key) {
            Some(id) => Some(Cell::Fixed(id)),
            None => None,
        },
    }
}

pub(super) fn encode_atom<K: Copy, Eq: slot_plan::Equality<K>, D: Vocabulary<K>>(
    dictionary: &D,
    slots: &[K],
    atom: &[Token<K>; 4],
    default: u32,
) -> Option<[Cell; 4]> {
    let (Some(g), Some(s), Some(p), Some(o)) = (
        encode_cell::<K, Eq, D>(dictionary, slots, atom[0], default),
        encode_cell::<K, Eq, D>(dictionary, slots, atom[1], default),
        encode_cell::<K, Eq, D>(dictionary, slots, atom[2], default),
        encode_cell::<K, Eq, D>(dictionary, slots, atom[3], default),
    ) else {
        return None;
    };
    Some([g, s, p, o])
}
