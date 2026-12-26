//! Secondary indexes for validated Pack rows. For a fixed object, SPO
//! already orders ties by (subject, predicate, graph). For a fixed predicate
//! the resulting OSP orders ties by (object, subject, graph).
use super::{Quad, matching_kernel::key};
use anyhow::Result;
use rayon::prelude::*;
use std::cmp::Reverse;
use std::collections::BinaryHeap;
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

fn graph_run_limit() -> usize {
    64
}

// Each physical graph is already sorted by SPOG. Keep one cached key per
// run. If there are more graphs, stable column passes preserve the existing
// graph tie order while rotating the three output buffers.
fn graph_runs(quads: &[Quad], check: &dyn Fn() -> Result<()>) -> Result<Option<Vec<Range<usize>>>> {
    let mut runs = Vec::new();
    let mut start = 0;
    let mut graph = quads[0][0];
    for (window, rows) in quads.chunks(index_width()).enumerate() {
        check()?;
        for (offset, quad) in rows.iter().enumerate() {
            if quad[0] != graph {
                if runs.len() + 1 == graph_run_limit() {
                    return Ok(None);
                }
                let end = window * index_width() + offset;
                runs.push(start..end);
                start = end;
                graph = quad[0];
            }
        }
    }
    runs.push(start..quads.len());
    Ok(Some(runs))
}

pub(super) fn primary<const CHECKED: bool>(
    quads: &[Quad],
    terms: usize,
    spo: &mut [u32],
    pos: &mut [u32],
    osp: &mut [u32],
    check: &dyn Fn() -> Result<()>,
) -> Result<()> {
    if !CHECKED || quads.len() < index_width() {
        if quads
            .first()
            .is_some_and(|first| quads.iter().any(|quad| quad[0] != first[0]))
        {
            spo.par_sort_unstable_by_key(|&id| key(quads[id as usize], 0));
        }
        return Ok(());
    }
    if quads.first().map(|q| q[0]) == quads.last().map(|q| q[0]) {
        return Ok(());
    }
    let Some(runs) = graph_runs(quads, check)? else {
        let object_column = 3;
        let predicate_column = 2;
        let subject_column = 1;
        if dense_primary(quads.len(), terms) {
            return primary_counted(
                quads,
                terms,
                [object_column, predicate_column, subject_column],
                spo,
                pos,
                osp,
                check,
            );
        }
        radix_column(
            spo,
            osp,
            Some(pos),
            |id| quads[id as usize][object_column],
            check,
        )?;
        radix_column(
            osp,
            pos,
            Some(spo),
            |id| quads[id as usize][predicate_column],
            check,
        )?;
        return radix_column(
            pos,
            spo,
            Some(osp),
            |id| quads[id as usize][subject_column],
            check,
        );
    };
    let mut heads = BinaryHeap::new();
    index_windows::<true>(runs.len(), check, |window| {
        for run in &runs[window] {
            heads.push(Reverse((key(quads[run.start], 0), run.start, run.end)));
        }
    })?;
    index_windows::<true>(spo.len(), check, |window| {
        for output in &mut spo[window] {
            let mut head = heads.peek_mut().expect("one head per nonempty run");
            let Reverse((_, position, end)) = *head;
            *output = position as u32;
            let next = position + 1;
            if next == end {
                std::collections::binary_heap::PeekMut::pop(head);
            } else {
                *head = Reverse((key(quads[next], 0), next, end));
            }
        }
    })
}

fn dense_primary(rows: usize, terms: usize) -> bool {
    terms != 0 && terms <= rows / 4
}

// Counts depend on the set of row IDs, so a single physical-order scan
// supplies each pass. Move the unused counts out before overwriting a
// buffer with its next permutation.
fn primary_counted(
    quads: &[Quad],
    terms: usize,
    [object, predicate, subject]: [usize; 3],
    spo: &mut [u32],
    pos: &mut [u32],
    osp: &mut [u32],
    check: &dyn Fn() -> Result<()>,
) -> Result<()> {
    let (objects, rest) = pos[..3 * terms].split_at_mut(terms);
    let (predicates, subjects) = rest.split_at_mut(terms);
    index_windows::<true>(terms, check, |window| {
        objects[window.clone()].fill(0);
        predicates[window.clone()].fill(0);
        subjects[window].fill(0);
    })?;
    index_windows::<true>(quads.len(), check, |window| {
        for quad in &quads[window] {
            let o = &mut objects[quad[object] as usize];
            *o = increment(*o);
            let p = &mut predicates[quad[predicate] as usize];
            *p = increment(*p);
            let s = &mut subjects[quad[subject] as usize];
            *s = increment(*s);
        }
    })?;
    distribute_counted::<true>(
        spo,
        osp,
        objects,
        |id| quads[id as usize][object] as usize,
        check,
    )?;
    index_windows::<true>(2 * terms, check, |window| {
        spo[window.clone()].copy_from_slice(&pos[terms + window.start..terms + window.end]);
    })?;
    distribute_counted::<true>(
        osp,
        pos,
        &mut spo[..terms],
        |id| quads[id as usize][predicate] as usize,
        check,
    )?;
    index_windows::<true>(terms, check, |window| {
        osp[window.clone()].copy_from_slice(&spo[terms + window.start..terms + window.end]);
    })?;
    distribute_counted::<true>(
        pos,
        spo,
        &mut osp[..terms],
        |id| quads[id as usize][subject] as usize,
        check,
    )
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
    input: &[u32],
    output: &mut [u32],
    cursors: &mut [u32],
    digit: impl Fn(u32) -> usize,
    check: &dyn Fn() -> Result<()>,
) -> Result<()> {
    index_windows::<CHECKED>(input.len(), check, |window| {
        for &id in &input[window] {
            let slot = &mut cursors[digit(id)];
            *slot = increment(*slot);
        }
    })?;
    distribute_counted::<CHECKED>(input, output, cursors, digit, check)
}

fn distribute_counted<const CHECKED: bool>(
    input: &[u32],
    output: &mut [u32],
    cursors: &mut [u32],
    digit: impl Fn(u32) -> usize,
    check: &dyn Fn() -> Result<()>,
) -> Result<()> {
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
            let slot = &mut cursors[digit(id)];
            output[*slot as usize] = id;
            *slot = increment(*slot);
        }
    })
}

#[inline]
fn radix_byte(key: u32, byte: usize) -> usize {
    usize::from(key.to_le_bytes()[byte])
}

fn compact_span(distance: usize, rows: usize) -> bool {
    distance < rows / 4
}

fn allocate_cursors(len: usize, check: &dyn Fn() -> Result<()>) -> Result<Vec<u32>> {
    check()?;
    let mut rows = Vec::new();
    rows.try_reserve_exact(len)?;
    index_windows::<true>(len, check, |window| rows.resize(window.end, 0))?;
    Ok(rows)
}

// A compact key span uses one stable distribution. Larger spans go from
// least to most significant byte, omitting bytes shared by all inputs.
// The POS buffer is still spare while we build OSP.
fn radix_column(
    input: &[u32],
    output: &mut [u32],
    spare: Option<&mut [u32]>,
    field: impl Fn(u32) -> u32,
    check: &dyn Fn() -> Result<()>,
) -> Result<()> {
    let first = input.first().copied().map_or(0, &field);
    let mut variation = 0;
    let mut lower = first;
    let mut upper = first;
    index_windows::<true>(input.len(), check, |window| {
        for &id in &input[window] {
            let key = field(id);
            variation |= first ^ key;
            lower = lower.min(key);
            upper = upper.max(key);
        }
    })?;
    let active = variation.to_le_bytes().map(|byte| byte != 0);
    let passes = active.into_iter().filter(|&active| active).count();
    if passes == 0 {
        return index_windows::<true>(input.len(), check, |window| {
            output[window.clone()].copy_from_slice(&input[window]);
        });
    }
    let distance = (upper - lower) as usize;
    if distance < 256 {
        return distribute::<true>(
            input,
            output,
            &mut [0; 256],
            |id| (field(id) - lower) as usize,
            check,
        );
    }
    if compact_span(distance, input.len()) {
        let mut scratch;
        let cursors = if let Some(work) = spare {
            let cursors = &mut work[..distance + 1];
            index_windows::<true>(cursors.len(), check, |window| cursors[window].fill(0))?;
            cursors
        } else {
            scratch = allocate_cursors(distance + 1, check)?;
            scratch.as_mut_slice()
        };
        return distribute::<true>(
            input,
            output,
            cursors,
            |id| (field(id) - lower) as usize,
            check,
        );
    }

    let mut scratch;
    let spare = match (passes, spare) {
        (1, _) => &mut [][..],
        (_, Some(spare)) => spare,
        _ => {
            scratch = allocate_cursors(input.len(), check)?;
            scratch.as_mut_slice()
        }
    };
    let (mut source, mut target) = if passes.is_multiple_of(2) {
        (output, spare)
    } else {
        (spare, output)
    };
    let mut original = Some(input);
    for (byte, active) in active.into_iter().enumerate() {
        if active {
            let input = original.take().unwrap_or(&*source);
            distribute::<true>(
                input,
                target,
                &mut [0; 256],
                |id| radix_byte(field(id), byte),
                check,
            )?;
            std::mem::swap(&mut source, &mut target);
        }
    }
    Ok(())
}

pub(super) fn secondary<const CHECKED: bool>(
    quads: &[Quad],
    terms: usize,
    spo: &[u32],
    osp: &mut [u32],
    pos: &mut [u32],
    check: &dyn Fn() -> Result<()>,
) -> Result<()> {
    let object = 3;
    let predicate = 2;
    if dense(quads.len(), terms) {
        let mut cursors = vec![0u32; terms];
        distribute::<CHECKED>(
            spo,
            osp,
            &mut cursors,
            |id| quads[id as usize][object] as usize,
            check,
        )?;
        index_windows::<CHECKED>(terms, check, |window| {
            let cursors = &mut cursors[window];
            cursors.fill(0);
        })?;
        distribute::<CHECKED>(
            osp,
            pos,
            &mut cursors,
            |id| quads[id as usize][predicate] as usize,
            check,
        )?;
    } else if CHECKED && quads.len() >= index_width() {
        radix_column(spo, osp, Some(pos), |id| quads[id as usize][object], check)?;
        check()?;
        radix_column(osp, pos, None, |id| quads[id as usize][predicate], check)?;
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
    use super::{
        advance, compact_span, dense, dense_primary, graph_runs, increment, index_windows, primary,
        primary_counted, radix_column, secondary,
    };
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
    fn sparse_radix_preserves_full_keys_and_stops_inside_the_first_index() {
        let mut rows = Vec::new();
        for g in [3, 41, DEFAULT_GRAPH] {
            for s in 0u32..4099 {
                let p = s.wrapping_mul(0x9e37_79b9) >> 1;
                let o = p.rotate_left(14) >> 1;
                rows.push([g, s, p, o]);
            }
        }
        let terms = (i32::MAX as usize) + 1;
        let spo = expected(&rows, [1, 2, 3, 0]);
        let mut osp = vec![u32::MAX; rows.len()];
        let mut pos = osp.clone();
        let polls = Cell::new(0);
        let err = secondary::<true>(&rows, terms, &spo, &mut osp, &mut pos, &|| {
            polls.set(polls.get() + 1);
            anyhow::ensure!(polls.get() < 2, "sparse byte scan stopped");
            Ok(())
        })
        .unwrap_err();
        assert_eq!(err.to_string(), "sparse byte scan stopped");
        assert!(osp.iter().chain(&pos).all(|&id| id == u32::MAX));

        secondary::<true>(&rows, terms, &spo, &mut osp, &mut pos, &|| Ok(())).unwrap();
        assert_eq!(osp, expected(&rows, [3, 1, 2, 0]));
        assert_eq!(pos, expected(&rows, [2, 3, 1, 0]));
    }

    #[test]
    fn compact_predicate_span_fits_at_the_exact_boundary() {
        assert!(compact_span(256, 1028));
        assert!(!compact_span(256, 1027));
        let input: Vec<u32> = (0..12_289).rev().collect();
        let predicate = |row| 256 + row % 257;
        let mut expected = input.clone();
        expected.sort_by_key(|&id| predicate(id));
        let mut output = vec![u32::MAX; input.len()];
        let polls = Cell::new(0);
        let result = radix_column(&input, &mut output, None, predicate, &|| {
            polls.set(polls.get() + 1);
            anyhow::ensure!(polls.get() != 6, "stop before initializing counters");
            Ok(())
        });
        assert_eq!(
            result.unwrap_err().to_string(),
            "stop before initializing counters"
        );
        assert!(output.iter().all(|&id| id == u32::MAX));

        polls.set(0);
        radix_column(&input, &mut output, None, predicate, &|| {
            polls.set(polls.get() + 1);
            Ok(())
        })
        .unwrap();
        assert_eq!(output, expected);
        assert_eq!(polls.get(), 15);
    }

    #[test]
    fn primary_orders_graph_runs_and_stable_column_passes_by_the_full_key() {
        for graph_count in [1u32, 5, 64, 65, 129] {
            let rows: Vec<Quad> = (0..graph_count)
                .flat_map(|graph| {
                    let graph = if graph + 1 == graph_count {
                        DEFAULT_GRAPH
                    } else {
                        graph
                    };
                    (0..129).map(move |s| [graph, s, 0, s])
                })
                .collect();
            let order = expected(&rows, [1, 2, 3, 0]);
            assert_eq!(
                graph_runs(&rows, &|| Ok(())).unwrap().is_some(),
                graph_count <= 64
            );
            let mut spo: Vec<u32> = (0..rows.len() as u32).collect();
            for terms in [129, 5000] {
                spo.iter_mut()
                    .enumerate()
                    .for_each(|(i, id)| *id = i as u32);
                let mut pos = spo.clone();
                let mut osp = spo.clone();
                primary::<true>(&rows, terms, &mut spo, &mut pos, &mut osp, &|| Ok(())).unwrap();
                assert_eq!(spo, order, "graphs: {graph_count}, terms: {terms}");
            }
        }
    }

    #[test]
    fn counted_primary_bounds_scratch_and_stops_before_writing_the_next_window() {
        assert!(dense_primary(4096, 1024));
        assert!(!dense_primary(4095, 1024));
        assert!(!dense_primary(4096, 0));
        let rows: Vec<Quad> = (0..65)
            .flat_map(|g| (0..65).map(move |s| [g, s, 0, (s + g) % 65]))
            .collect();
        let mut spo: Vec<u32> = (0..rows.len() as u32).collect();
        let mut pos = spo.clone();
        let mut osp = vec![u32::MAX; rows.len()];
        let polls = Cell::new(0);
        let error = primary_counted(&rows, 65, [3, 2, 1], &mut spo, &mut pos, &mut osp, &|| {
            polls.set(polls.get() + 1);
            anyhow::ensure!(polls.get() != 6, "stop in counted SPO scatter");
            Ok(())
        })
        .unwrap_err();
        assert_eq!(error.to_string(), "stop in counted SPO scatter");
        assert_eq!(osp.iter().filter(|&&id| id != u32::MAX).count(), 4096);
    }

    #[test]
    fn primary_checks_again_before_emitting_the_second_window() {
        let rows: Vec<Quad> = [0, DEFAULT_GRAPH]
            .into_iter()
            .flat_map(|g| (0..2200).map(move |s| [g, s, 0, s]))
            .collect();
        let expected = expected(&rows, [1, 2, 3, 0]);
        let mut spo = vec![u32::MAX; rows.len()];
        let mut pos = vec![];
        let mut osp = vec![];
        let polls = Cell::new(0);
        let error = primary::<true>(&rows, 5000, &mut spo, &mut pos, &mut osp, &|| {
            polls.set(polls.get() + 1);
            anyhow::ensure!(polls.get() != 5, "stop during SPO merge");
            Ok(())
        })
        .unwrap_err();
        assert_eq!(error.to_string(), "stop during SPO merge");
        assert_eq!(&spo[..4096], &expected[..4096]);
        assert_eq!(spo[4096], u32::MAX);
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
