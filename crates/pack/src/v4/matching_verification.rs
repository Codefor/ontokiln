//! Native oracle tests and opt-in bounded model checking for `PackV4::matching`.
use super::{DEFAULT_GRAPH, Metadata, PackV4, Quad, View};

const ROWS: [Quad; 4] = [
    [1, 2, 0, 3],
    [1, 2, 1, 0],
    [4, 2, 0, 3],
    [DEFAULT_GRAPH, 0, 2, 1],
];
type Query = [Option<u32>; 4]; // s, p, o, g

fn fixture(asserted: u8) -> PackV4 {
    // We construct a valid, concrete layout so the solver stays focused on
    // matching and does not need to verify RDF parsing, sorting, or Rayon.
    // The native test separately checks the fixture with PackV4::validate.
    PackV4 {
        terms: vec![
            "<urn:a>".into(),
            "<urn:b>".into(),
            "<urn:c>".into(),
            "<urn:d>".into(),
            "<urn:e>".into(),
        ],
        quads: ROWS.to_vec(),
        asserted: vec![asserted],
        spo: vec![3, 0, 2, 1],
        pos: vec![0, 2, 1, 3],
        osp: vec![1, 3, 0, 2],
        source_offsets: vec![0, 0, 0, 0, 0],
        source_ids: vec![],
        metadata: Metadata::new("datalog-v1", true),
    }
}

// Reference contract: compare coordinates and visibility directly against the
// fixture. No index, key ordering, partition point, or production view helper.
fn permits(constraint: Option<u32>, actual: u32) -> bool {
    match constraint {
        Some(value) => value == actual,
        None => true,
    }
}

fn scan(query: Query, view: View, asserted: u8) -> u8 {
    let [s, p, o, g] = query;
    let mut rows = 0;
    let mut row = 0;
    while row < ROWS.len() {
        let bit = 1u8 << row;
        let is_asserted = (asserted & bit) != 0;
        let visible = match view {
            View::Closure => true,
            View::Asserted => is_asserted,
            View::Inferred => !is_asserted,
        };
        let [rg, rs, rp, ro] = ROWS[row];
        if visible && permits(s, rs) && permits(p, rp) && permits(o, ro) && permits(g, rg) {
            rows |= bit;
        }
        row += 1;
    }
    rows
}

fn indexed(pack: &PackV4, query: Query, view: View) -> u8 {
    let [s, p, o, g] = query;
    let mut rows = 0u8;
    for (row, data) in pack.matching(s, p, o, g, view) {
        assert!(row < ROWS.len(), "indexed row outside the fixture");
        let [g, s, p, o] = data;
        let [expected_g, expected_s, expected_p, expected_o] = ROWS[row];
        assert!(
            g == expected_g && s == expected_s && p == expected_p && o == expected_o,
            "indexed row returned a different quad"
        );
        let bit = 1u8 << row;
        assert!(rows & bit == 0, "indexed row repeated");
        rows |= bit;
    }
    rows
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn symbolic_default_graph_boundary() {
    let default_or_any_graph = kani::any::<u8>();
    let graph = (default_or_any_graph != 0).then_some(kani::any::<u32>());
    let query = [Some(0), Some(2), Some(1), graph];
    let view = match kani::any::<u8>() {
        0 => View::Asserted,
        1 => View::Inferred,
        _ => View::Closure,
    };
    let asserted = kani::any::<u8>() & 0x0f;
    let pack = fixture(asserted);
    assert!(
        indexed(&pack, query, view) == scan(query, view, asserted),
        "indexed result differs from scan oracle"
    );
    core::mem::forget(pack);
}

#[cfg(kani)]
#[kani::proof]
#[kani::unwind(6)]
fn symbolic_matching_equals_scan() {
    let bound: u8 = kani::any();
    let query = [
        (bound & 1 != 0).then_some(kani::any()),
        (bound & 2 != 0).then_some(kani::any()),
        (bound & 4 != 0).then_some(kani::any()),
        (bound & 8 != 0).then_some(kani::any()),
    ];
    let view = match kani::any::<u8>() {
        0 => View::Asserted,
        1 => View::Inferred,
        _ => View::Closure,
    };
    let asserted = kani::any::<u8>() & 0x0f;
    let pack = fixture(asserted);
    assert!(
        indexed(&pack, query, view) == scan(query, view, asserted),
        "indexed result differs from scan oracle"
    );
    // Heap destruction is not a property of matching and is outside this demo.
    core::mem::forget(pack);
}

#[cfg(test)]
#[test]
fn native_matching_equals_scan() {
    let choices = [
        None,
        Some(0),
        Some(1),
        Some(2),
        Some(3),
        Some(4),
        Some(5),
        Some(u32::MAX),
    ];
    for asserted in 0..16 {
        let pack = fixture(asserted);
        pack.validate()
            .expect("demo fixture must be a valid Pack v4");
        for s in choices {
            for p in choices {
                for o in choices {
                    for g in choices {
                        let query = [s, p, o, g];
                        for view in [View::Asserted, View::Inferred, View::Closure] {
                            let actual = indexed(&pack, query, view);
                            let expected = scan(query, view, asserted);
                            assert_eq!(
                                actual, expected,
                                "query {query:?}, {view:?}, assertion bits {asserted:04b}"
                            );
                            if g.is_none() {
                                let mut triples: Vec<_> = ROWS
                                    .iter()
                                    .enumerate()
                                    .filter(|(id, _)| expected & (1 << id) != 0)
                                    .map(|(_, &[_, s, p, o])| [s, p, o])
                                    .collect();
                                triples.sort_unstable();
                                triples.dedup();
                                let mut union: Vec<_> = pack.union_triples(s, p, o, view).collect();
                                union.sort_unstable();
                                assert_eq!(
                                    union, triples,
                                    "union {query:?}, {view:?}, assertion bits {asserted:04b}"
                                );
                            }
                        }
                    }
                }
            }
        }
    }
    eprintln!(
        "PASS: {} native comparisons on valid Pack v4 layouts",
        16 * 3 * choices.len().pow(4)
    );
}

#[cfg(test)]
#[test]
fn native_upper_bound_witness() {
    const FIXED_ASSERTIONS: u8 = 0b1001;
    let pack = fixture(FIXED_ASSERTIONS);
    let query = [Some(0), Some(2), Some(1), Some(DEFAULT_GRAPH)];
    let expected = scan(query, View::Closure, FIXED_ASSERTIONS);
    assert_eq!(
        expected, 0b1000,
        "fixed expected row must come from the default graph"
    );
    assert_eq!(
        indexed(&pack, query, View::Closure),
        expected,
        "fully bound default-graph quad was lost"
    );
}

/// Compare acceptance with independently sorted row IDs. Vary just one
/// index at a time, including all short, exact-length and overlong layouts.
#[cfg(test)]
#[test]
fn index_acceptance_matches_sorted_rows() {
    use super::matching_kernel::IndexCheck;
    let choices = [0u32, 1, 2, 3, ROWS.len() as u32, u32::MAX];
    for order in 0..3 {
        let mut expected: Vec<u32> = (0..ROWS.len() as u32).collect();
        expected.sort_by_key(|&row| {
            let [g, s, p, o] = ROWS[row as usize];
            match order {
                0 => (s, p, o, g),
                1 => (p, o, s, g),
                _ => (o, s, p, g),
            }
        });
        let mut pack = fixture(0b1001);
        let mut accepted = 0;
        for length in 0..=ROWS.len() + 1 {
            for mut code in 0..choices.len().pow(length as u32) {
                let index = match order {
                    0 => &mut pack.spo,
                    1 => &mut pack.pos,
                    _ => &mut pack.osp,
                };
                index.clear();
                for _ in 0..length {
                    index.push(choices[code % choices.len()]);
                    code /= choices.len();
                }
                let valid = *index == expected;
                let actual = matches!(pack.index_integrity(), IndexCheck::Valid);
                assert_eq!(actual, valid, "order {order}, length {length}");
                accepted += usize::from(actual);
            }
        }
        assert_eq!(accepted, 1);
    }
}

#[cfg(test)]
#[test]
fn candidate_bounds_include_filtered_rows_and_shrink_during_iteration() {
    let pack = fixture(0b1001);
    // Two physical rows share a triple. The first graph is skipped by both
    // the graph and the visibility filter in the second query.
    for (graph, view, first, left) in [(None, View::Closure, 0, 1), (Some(4), View::Inferred, 2, 0)]
    {
        let mut rows = pack.matching(Some(2), Some(0), Some(3), graph, view);
        assert_eq!(rows.size_hint(), (0, Some(2)));
        assert_eq!(rows.next().unwrap().0, first);
        assert_eq!(rows.size_hint(), (0, Some(left)));
        assert_eq!(rows.by_ref().count(), left);
        assert_eq!(rows.size_hint(), (0, Some(0)));
    }
}
