//! The stored term key must agree with the RDF codec used by lookups.

pub(super) fn canonical_spelling(stored: &[u8], emitted: &[u8]) -> bool {
    if stored.len() != emitted.len() {
        return false;
    }
    let mut i = 0;
    while i < stored.len() {
        if stored[i] != emitted[i] {
            return false;
        }
        i += 1;
    }
    true
}
