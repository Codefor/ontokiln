//! Secondary indexes for validated Pack rows. For a fixed object, SPO
//! already orders ties by (subject, predicate, graph). For a fixed predicate
//! the resulting OSP orders ties by (object, subject, graph).
use super::{Quad, key};
use anyhow::Result;
use rayon::prelude::*;
use std::ops::Range;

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

fn index_width() -> usize {
    4096
}

fn index_windows<const CHECKED: bool>(
    rows: usize,
    check: &dyn Fn() -> Result<()>,
    mut apply: impl FnMut(Range<usize>),
) -> Result<()> {
    if CHECKED {
        for start in (0..rows).step_by(index_width()) {
            check()?;
            apply(start..start.saturating_add(index_width()).min(rows));
        }
    } else {
        apply(0..rows);
    }
    Ok(())
}

// The caller provides zeroed counters. Each pass reads its input in order
// and overwrites all output slots. Never bucket on the graph sentinel.
fn distribute<const CHECKED: bool>(
    quads: &[Quad],
    input: &[u32],
    output: &mut [u32],
    cursors: &mut [u32],
    column: usize,
    check: &dyn Fn() -> Result<()>,
) -> Result<()> {
    index_windows::<CHECKED>(input.len(), check, |window| {
        for &id in &input[window] {
            let slot = &mut cursors[quads[id as usize][column] as usize];
            *slot = increment(*slot);
        }
    })?;
    let mut start = 0;
    index_windows::<CHECKED>(cursors.len(), check, |window| {
        for slot in &mut cursors[window] {
            let size = *slot;
            *slot = start;
            start = advance(start, size);
        }
    })?;
    index_windows::<CHECKED>(input.len(), check, |window| {
        for &id in &input[window] {
            let slot = &mut cursors[quads[id as usize][column] as usize];
            output[*slot as usize] = id;
            *slot = increment(*slot);
        }
    })
}

pub(super) fn secondary<const CHECKED: bool>(
    quads: &[Quad],
    terms: usize,
    spo: &[u32],
    osp: &mut [u32],
    pos: &mut [u32],
    check: &dyn Fn() -> Result<()>,
) -> Result<()> {
    if dense(quads.len(), terms) {
        let object = 3;
        let predicate = 2;
        let mut cursors = vec![0u32; terms];
        distribute::<CHECKED>(quads, spo, osp, &mut cursors, object, check)?;
        index_windows::<CHECKED>(terms, check, |window| {
            let cursors = &mut cursors[window];
            cursors.fill(0);
        })?;
        distribute::<CHECKED>(quads, osp, pos, &mut cursors, predicate, check)?;
    } else {
        pos.par_sort_unstable_by_key(|&i| key(quads[i as usize], 1));
        if CHECKED {
            check()?;
        }
        osp.par_sort_unstable_by_key(|&i| key(quads[i as usize], 2));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::super::{DEFAULT_GRAPH, Metadata, PackV4, Quad, Statement};
    use super::{advance, dense, increment, index_windows, secondary};
    use std::cell::Cell;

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

    #[test]
    fn index_windows_reject_before_applying_the_second_window() {
        let polls = Cell::new(0);
        let mut ranges = Vec::new();
        let result = index_windows::<true>(
            4097,
            &|| {
                polls.set(polls.get() + 1);
                anyhow::ensure!(polls.get() < 2, "index window stopped");
                Ok(())
            },
            |range| ranges.push(range),
        );
        assert_eq!(result.unwrap_err().to_string(), "index window stopped");
        assert_eq!(polls.get(), 2);
        assert_eq!(ranges.len(), 1);
        assert_eq!(ranges[0], 0..4096);
    }

    #[test]
    fn sparse_stop_keeps_the_second_sort_unstarted() {
        let rows = [[DEFAULT_GRAPH, 0, 0, 2], [DEFAULT_GRAPH, 1, 0, 1]];
        let mut osp = [0, 1];
        let mut pos = [0, 1];
        let stopped = secondary::<true>(&rows, 3, &[0, 1], &mut osp, &mut pos, &|| {
            anyhow::bail!("stop between index sorts")
        });
        assert_eq!(stopped.unwrap_err().to_string(), "stop between index sorts");
        assert_eq!(pos, [1, 0]);
        assert_eq!(osp, [0, 1]);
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
            for s in 0..512 {
                for p in [0, 7, 63] {
                    for o in [0, 63, s] {
                        rows.push([graph, s, p, o]);
                    }
                }
            }
        }
        rows.sort_unstable();
        rows.dedup();
        assert!(dense(rows.len(), 512));
        let spo = expected(&rows, [1, 2, 3, 0]);
        let mut osp = vec![u32::MAX; rows.len()];
        let mut pos = osp.clone();
        let expected_osp = expected(&rows, [3, 1, 2, 0]);
        let expected_pos = expected(&rows, [2, 3, 1, 0]);
        secondary::<false>(&rows, 512, &spo, &mut osp, &mut pos, &|| {
            panic!("unchecked indexes must not poll")
        })
        .unwrap();
        assert_eq!(osp, expected_osp);
        assert_eq!(pos, expected_pos);
        osp.fill(u32::MAX);
        pos.fill(u32::MAX);
        let polls = Cell::new(0);
        secondary::<true>(&rows, 512, &spo, &mut osp, &mut pos, &|| {
            polls.set(polls.get() + 1);
            Ok(())
        })
        .unwrap();
        assert_eq!(osp, expected_osp);
        assert_eq!(pos, expected_pos);
        assert_eq!(polls.get(), 4 * rows.len().div_ceil(4096) + 3);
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
