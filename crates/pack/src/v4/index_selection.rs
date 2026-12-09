/// Return the index with the longest bound prefix, preferring SPO, then POS,
/// then OSP for ties. The numeric IDs also identify the key order in Pack v4.
#[inline]
pub(crate) fn select_index(subject: bool, predicate: bool, object: bool) -> usize {
    if predicate {
        if subject { 0 } else { 1 }
    } else if object {
        2
    } else {
        0
    }
}
