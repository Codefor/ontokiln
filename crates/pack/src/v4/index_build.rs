//! Secondary indexes for validated Pack rows. For a fixed object, SPO
//! already orders ties by (subject, predicate, graph). For a fixed predicate
//! the resulting OSP orders ties by (object, subject, graph).
use super::{Quad, key};
use rayon::prelude::*;

fn dense(rows: usize, terms: usize) -> bool {
    terms != 0 && terms <= rows / 8
}

// Both counts and the cursor after the last placement are at most the
// row count. Pack admission requires that count to be below u32::MAX.
#[inline]
fn increment(value: u32) -> u32 {
    value + 1
}

#[inline]
fn advance(start: u32, size: u32) -> u32 {
    start + size
}

// The caller provides zeroed counters. Each pass reads its input in order
// and overwrites all output slots. Never bucket on the graph sentinel.
fn distribute(
    quads: &[Quad],
    input: &[u32],
    output: &mut [u32],
    cursors: &mut [u32],
    column: usize,
) {
    for &id in input {
        let slot = &mut cursors[quads[id as usize][column] as usize];
        *slot = increment(*slot);
    }
    let mut start = 0;
    for slot in cursors.iter_mut() {
        let size = *slot;
        *slot = start;
        start = advance(start, size);
    }
    for &id in input {
        let slot = &mut cursors[quads[id as usize][column] as usize];
        output[*slot as usize] = id;
        *slot = increment(*slot);
    }
}

pub(super) fn secondary(
    quads: &[Quad],
    terms: usize,
    spo: &[u32],
    osp: &mut [u32],
    pos: &mut [u32],
) {
    if dense(quads.len(), terms) {
        let object = 3;
        let predicate = 2;
        let mut cursors = vec![0u32; terms];
        distribute(quads, spo, osp, &mut cursors, object);
        cursors.fill(0);
        distribute(quads, osp, pos, &mut cursors, predicate);
    } else {
        pos.par_sort_unstable_by_key(|&i| key(quads[i as usize], 1));
        osp.par_sort_unstable_by_key(|&i| key(quads[i as usize], 2));
    }
}

#[cfg(test)]
mod tests {
    use super::super::{DEFAULT_GRAPH, Metadata, PackV4, Quad, Statement};
    use super::{advance, dense, increment, secondary};

    #[test]
    fn scratch_budget_and_u32_edges() {
        assert!(!dense(0, 0));
        assert!(!dense(31, 4));
        assert!(dense(32, 4));
        assert!(dense(104_500_000, 1_000_003));
        assert!(!dense(1, usize::MAX));
        assert_eq!(increment(u32::MAX - 2), u32::MAX - 1);
        assert_eq!(advance(u32::MAX - 3, 2), u32::MAX - 1);
    }

    // Spell the three orders independently of the production comparator.
    fn expected(rows: &[Quad], columns: [usize; 4]) -> Vec<u32> {
        let mut ids: Vec<_> = (0..rows.len() as u32).collect();
        ids.sort_by_key(|&id| columns.map(|i| rows[id as usize][i]));
        ids
    }

    #[test]
    fn dense_scatter_overwrites_every_slot_even_with_skew_and_empty_buckets() {
        let mut rows = vec![];
        for graph in [0, 1, DEFAULT_GRAPH] {
            for s in 0..64 {
                for p in [0, 7, 63] {
                    for o in [0, 63, s] {
                        rows.push([graph, s, p, o]);
                    }
                }
            }
        }
        rows.sort_unstable();
        rows.dedup();
        assert!(dense(rows.len(), 64));
        let spo = expected(&rows, [1, 2, 3, 0]);
        let mut osp = vec![u32::MAX; rows.len()];
        let mut pos = osp.clone();
        secondary(&rows, 64, &spo, &mut osp, &mut pos);
        assert_eq!(osp, expected(&rows, [3, 1, 2, 0]));
        assert_eq!(pos, expected(&rows, [2, 3, 1, 0]));
    }

    #[test]
    fn both_routes_match_full_key_sorts_after_compaction() {
        // Include every size on either side of the dispatch boundary.
        // The same physical triple occurs in three different graphs.
        let mut facts = Vec::new();
        for s in 0..5 {
            for p in 0..5 {
                for o in 0..5 {
                    for g in [DEFAULT_GRAPH, 0, 4] {
                        facts.push(Statement {
                            quad: [g, s, p, o],
                            asserted: true,
                            sources: vec![],
                        });
                    }
                }
            }
        }
        for n in (0..=43).chain([96, 191, 374, 375]) {
            let terms = (0..5).map(|i| format!("<urn:t{i}>")).collect();
            let input = facts[..n]
                .iter()
                .chain(facts[..n].iter().rev())
                .cloned()
                .collect();
            let meta = Metadata::new("no-rules-v1", true);
            let pack = PackV4::from_statements(terms, input, meta).unwrap();
            assert_eq!(pack.quads.len(), n);
            assert_eq!(dense(n, pack.terms.len()), n >= 40);
            assert_eq!(pack.spo, expected(&pack.quads, [1, 2, 3, 0]));
            assert_eq!(pack.osp, expected(&pack.quads, [3, 1, 2, 0]));
            assert_eq!(pack.pos, expected(&pack.quads, [2, 3, 1, 0]));
        }
    }
}
