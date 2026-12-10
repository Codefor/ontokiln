//! Fixed-width arithmetic for the Pack v4 checksummed body.
#[inline]
pub(super) fn matches_body_size(
    terms: usize,
    quads: usize,
    sources: usize,
    strings: usize,
    metadata: usize,
    observed: usize,
) -> bool {
    // Widen before adding or multiplying counts from the wire. For 32- and
    // 64-bit usize, the full sum fits in u128, even for malformed counts.
    let terms = terms as u128;
    let quads = quads as u128;
    let sources = sources as u128;
    let strings = strings as u128;
    let metadata = metadata as u128;
    let observed = observed as u128;
    #[allow(
        clippy::manual_div_ceil,
        reason = "The pinned source translator supports primitive arithmetic directly"
    )]
    let bitmap = (quads + 7) / 8;
    let length = 40
        + (terms + 1) * 8
        + strings
        + quads * 16
        + bitmap
        + quads * 12
        + (quads + 1) * 8
        + sources * 4
        + metadata;
    length == observed
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn requires_exact_size_including_partial_bitmap_byte() {
        assert!(matches_body_size(0, 0, 0, 0, 0, 56));
        assert!(matches_body_size(1, 9, 3, 7, 11, 420));
        assert!(!matches_body_size(1, 9, 3, 7, 11, 419));
        assert!(!matches_body_size(1, 9, 3, 7, 11, 421));
        assert!(!matches_body_size(
            usize::MAX,
            usize::MAX,
            usize::MAX,
            usize::MAX,
            usize::MAX,
            usize::MAX,
        ));
    }
}
