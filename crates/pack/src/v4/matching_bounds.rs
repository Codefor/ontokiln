//! The inclusive graph-coordinate comparison in the Pack upper bound.

/// Called when the first three key coordinates equal the upper bound.
#[inline]
pub(crate) fn upper_keeps(graph: u32, high_graph: u32) -> bool {
    graph <= high_graph
}
