//! Allocate one dense slot per variable name, in first-occurrence order.
pub(super) trait Equality<K> {
    fn same(a: K, b: K) -> bool;
}

pub(super) struct Text;

impl Equality<&str> for Text {
    fn same(a: &str, b: &str) -> bool {
        a == b
    }
}

pub(super) fn find<K: Copy, E: Equality<K>>(slots: &[K], name: K) -> Option<usize> {
    let mut i = 0;
    while i < slots.len() {
        if E::same(slots[i], name) {
            return Some(i);
        }
        i += 1;
    }
    None
}

pub(super) fn allocate<K: Copy, E: Equality<K>>(body_names: &[K]) -> Vec<K> {
    let mut slots = Vec::new();
    let mut i = 0;
    while i < body_names.len() {
        let name = body_names[i];
        if find::<K, E>(&slots, name).is_none() {
            slots.push(name);
        }
        i += 1;
    }
    slots
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn repeated_names_keep_their_first_slot() {
        let slots = allocate::<_, Text>(&["?z", "?z", "?x", "?a", "?z", "?x"]);
        assert_eq!(slots, ["?z", "?x", "?a"]);
        assert_eq!(find::<_, Text>(&slots, "?x"), Some(1));
        assert_eq!(find::<_, Text>(&slots, "?X"), None);
    }
}
