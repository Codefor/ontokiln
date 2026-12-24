//! The local dictionary only grows during one parser attempt. Retain the
//! most recent short IRI in each of two independent lanes. Never retain
//! pointers into the map, borrowed parser input or arbitrary-length keys.
use super::{HashMap, Result, Term, intern};

pub(super) struct Recent {
    bytes: [u8; 128],
    used: u8,
    id: u32,
}

fn eligible(width: usize) -> bool {
    width != 0 && width <= 128
}

impl Recent {
    pub(super) fn new() -> Self {
        Self {
            bytes: [0; 128],
            used: 0,
            id: 0,
        }
    }

    #[inline]
    fn matches(&self, key: &[u8]) -> bool {
        usize::from(self.used) == key.len() && &self.bytes[..key.len()] == key
    }

    #[inline]
    pub(super) fn resolve(&mut self, terms: &mut HashMap<Term, u32>, term: Term) -> Result<u32> {
        let Term::NamedNode(name) = &term else {
            return intern(terms, term);
        };
        let key = name.as_str().as_bytes();
        let width = key.len();
        if !eligible(width) {
            return intern(terms, term);
        }
        if self.matches(key) {
            return Ok(self.id);
        }
        // A failed insertion must not leave a new key paired with the old ID.
        self.used = 0;
        self.bytes[..width].copy_from_slice(key);
        self.id = intern(terms, term)?;
        self.used = width as u8;
        Ok(self.id)
    }
}
