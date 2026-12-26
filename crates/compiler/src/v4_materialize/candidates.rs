//! Shared traversal for a bucket of candidate row IDs or the full relation.
use ontokiln_pack::v4::Quad;

pub(super) struct Candidates<'a> {
    rows: &'a [Quad],
    index: Option<&'a [usize]>,
    cursor: usize,
}

impl<'a> Candidates<'a> {
    pub(super) fn new(rows: &'a [Quad], index: Option<&'a [usize]>) -> Self {
        Self {
            rows,
            index,
            cursor: 0,
        }
    }

    /// Limit a fresh cursor to the given suffix of the append-only relation.
    pub(super) fn suffix(self, first: usize) -> Self {
        if first == 0 {
            return self;
        }
        match self.index {
            Some(index) => {
                let offset = index.partition_point(|&row| row < first);
                Self::new(self.rows, Some(&index[offset..]))
            }
            None => Self::new(&self.rows[first..], None),
        }
    }
}

impl<'a> Iterator for Candidates<'a> {
    type Item = &'a Quad;

    fn next(&mut self) -> Option<Self::Item> {
        let len = match self.index {
            Some(index) => index.len(),
            None => self.rows.len(),
        };
        if self.cursor >= len {
            return None;
        }

        let row = match self.index {
            Some(index) => index[self.cursor],
            None => self.cursor,
        };
        self.cursor += 1;
        Some(&self.rows[row])
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn empty_bucket_is_not_a_full_scan() {
        let rows = [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11]];
        assert_eq!(
            Candidates::new(&rows, None).copied().collect::<Vec<_>>(),
            rows
        );
        assert_eq!(Candidates::new(&rows, Some(&[])).count(), 0);
        assert_eq!(
            Candidates::new(&rows, Some(&[2, 0, 2]))
                .copied()
                .collect::<Vec<_>>(),
            [rows[2], rows[0], rows[2]],
        );
    }

    #[test]
    fn ordered_suffix_keeps_its_first_row_and_holes_in_the_index() {
        let rows = [[0, 1, 2, 3], [4, 5, 6, 7], [8, 9, 10, 11], [12, 13, 14, 15]];
        let ids = [0, 1, 3];
        assert!(
            Candidates::new(&rows, Some(&ids))
                .suffix(1)
                .eq([&rows[1], &rows[3]])
        );
        assert!(Candidates::new(&rows, Some(&ids)).suffix(2).eq([&rows[3]]));
        assert_eq!(
            Candidates::new(&rows, Some(&ids))
                .suffix(rows.len())
                .count(),
            0
        );
        assert!(Candidates::new(&rows, None).suffix(1).eq(rows[1..].iter()));
        assert_eq!(Candidates::new(&rows, None).suffix(rows.len()).count(), 0);
        assert!(
            Candidates::new(&rows, Some(&ids))
                .suffix(0)
                .eq(ids.map(|id| &rows[id]))
        );
    }
}
