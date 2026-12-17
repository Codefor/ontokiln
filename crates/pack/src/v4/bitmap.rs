//! Assertion bitmap encoding and validation for physical Pack rows.
#[derive(Debug, PartialEq, Eq)]
// Distinguish Pack checks from the rule filter discriminant in joint extraction.
#[repr(u8)]
pub(super) enum Check {
    Valid,
    Length,
    Padding,
}

fn bytes_for(rows: usize) -> usize {
    let whole = rows / 8;
    let remainder = rows % 8;
    if remainder == 0 { whole } else { whole + 1 }
}

fn pack_byte(flags: &[bool], start: usize) -> u8 {
    let mut out = 0u8;
    let mut cursor = start;
    let mut bit = 0u32;
    while bit < 8 && cursor < flags.len() {
        if flags[cursor] {
            out |= 1u8 << bit;
        }
        cursor += 1;
        bit += 1;
    }
    out
}

pub(super) fn build(flags: &[bool]) -> Vec<u8> {
    let count = bytes_for(flags.len());
    let mut bytes = Vec::with_capacity(count);
    let mut i = 0;
    while i < count {
        bytes.push(pack_byte(flags, i * 8));
        i += 1;
    }
    bytes
}

pub(super) fn check(bytes: &[u8], rows: usize) -> Check {
    let count = bytes_for(rows);
    if bytes.len() != count {
        return Check::Length;
    }
    let remainder = rows % 8;
    if remainder != 0 && bytes[count - 1] >> remainder != 0 {
        return Check::Padding;
    }
    Check::Valid
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bitmap_covers_every_padding_width_and_byte_boundary() {
        let flags = [true, false, true, false, false, false, false, true, true];
        assert_eq!(build(&flags), vec![0x85, 1]);
        assert_eq!(check(&build(&flags), flags.len()), Check::Valid);
        assert_eq!(check(&[], 0), Check::Valid);
        assert_eq!(check(&[0], 0), Check::Length);
        assert_eq!(check(&[0x85], flags.len()), Check::Length);
        for used in 1..=8 {
            for byte in 0..=u8::MAX {
                let expected = if u16::from(byte) < 2u16.pow(used) {
                    Check::Valid
                } else {
                    Check::Padding
                };
                assert_eq!(check(&[byte], used as usize), expected);
            }
        }
    }
}
