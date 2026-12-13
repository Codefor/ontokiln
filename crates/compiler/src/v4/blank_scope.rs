//! Byte-level namespace for parser-local RDF blank-node ordinals.
fn decimal(out: &mut Vec<u8>, value: usize) {
    if value >= 10 {
        decimal(out, value / 10);
    }
    out.push(b'0' + (value % 10) as u8);
}

pub(super) fn source_number(offset: usize, document: usize) -> usize {
    offset + document
}

/// Retain the established canonical spelling f<document>n<ordinal>.
pub(super) fn label(document: usize, ordinal: usize) -> Vec<u8> {
    let mut out = Vec::new();
    out.push(b'f');
    decimal(&mut out, document);
    out.push(b'n');
    decimal(&mut out, ordinal);
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn scope_preserves_the_canonical_decimal_text_with_ambiguous_digit_prefixes() {
        assert_ne!(label(1, 23), label(12, 3));
        for value in [0, 1, 9, 10, 11, 123, usize::MAX] {
            assert_eq!(label(value, 0), format!("f{value}n0").into_bytes());
            assert_eq!(label(0, value), format!("f0n{value}").into_bytes());
        }
        assert_eq!(source_number(7, 3), 10);
    }
}
