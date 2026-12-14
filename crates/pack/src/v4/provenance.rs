//! Validation shared by Pack construction and wire decoding.
use super::matching_kernel::is_asserted;

#[derive(Debug, PartialEq, Eq)]
// Distinguish Pack checks from the rule filter discriminant in joint extraction.
#[repr(u8)]
pub(super) enum Check {
    Valid,
    Offsets,
    Range,
    InferredSources,
    Document,
    Order,
}

fn check_row(ids: &[u32], lo: usize, hi: usize, document_count: usize) -> Check {
    let mut cursor = lo;
    while cursor < hi {
        let id = ids[cursor];
        if id as usize >= document_count {
            return Check::Document;
        }
        if cursor > lo && ids[cursor - 1] >= id {
            return Check::Order;
        }
        cursor += 1;
    }
    Check::Valid
}

pub(super) fn check(
    offsets: &[u64],
    ids: &[u32],
    row_count: usize,
    document_count: usize,
    asserted: &[u8],
) -> Check {
    let n = offsets.len();
    if n == 0 || n - 1 != row_count {
        return Check::Offsets;
    }
    let end = ids.len() as u64;
    if offsets[0] != 0 || offsets[n - 1] != end {
        return Check::Offsets;
    }
    let mut row = 0;
    let mut result = Check::Valid;
    while row < row_count {
        result = check_entry(offsets, ids, asserted, row, end, document_count);
        if !matches!(result, Check::Valid) {
            break;
        }
        row += 1;
    }
    result
}

fn check_entry(
    offsets: &[u64],
    ids: &[u32],
    asserted: &[u8],
    row: usize,
    end: u64,
    document_count: usize,
) -> Check {
    let lo = offsets[row];
    let hi = offsets[row + 1];
    if lo > hi || hi > end {
        return Check::Range;
    }
    if lo != hi && !is_asserted(asserted, row) {
        return Check::InferredSources;
    }
    check_row(ids, lo as usize, hi as usize, document_count)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn provenance_accepts_only_canonical_ranges_and_asserted_sources() {
        assert_eq!(check(&[0], &[], 0, 0, &[]), Check::Valid);
        assert_eq!(check(&[0, 2, 2], &[0, 2], 2, 3, &[1]), Check::Valid);
        assert_eq!(check(&[0, 2], &[0], 1, 3, &[1]), Check::Offsets);
        assert_eq!(check(&[0, u64::MAX, 1], &[0], 2, 3, &[3]), Check::Range);
        assert_eq!(check(&[0, 1], &[0], 1, 3, &[0]), Check::InferredSources);
        assert_eq!(check(&[0, 1], &[3], 1, 3, &[1]), Check::Document);
        assert_eq!(check(&[0, 2], &[1, 1], 1, 3, &[1]), Check::Order);
        assert_eq!(check(&[0, 2], &[1, 0], 1, 3, &[1]), Check::Order);
    }
}
