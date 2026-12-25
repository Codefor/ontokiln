//! Executable Pack v4 search kernel. This same module is captured by Charon.
//! Pack decoding and ownership are handled by the caller.

#[path = "index_selection.rs"]
mod index_selection;
#[path = "matching_bounds.rs"]
mod matching_bounds;

/// Columns are graph, subject, predicate, object. IDs are local to the Pack.
pub type Quad = [u32; 4];

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum View {
    Asserted,
    Inferred,
    Closure,
}

#[derive(Clone, Copy)]
pub(crate) struct Query {
    pub(crate) subject: Option<u32>,
    pub(crate) predicate: Option<u32>,
    pub(crate) object: Option<u32>,
    pub(crate) graph: Option<u32>,
    pub(crate) view: View,
}

#[inline]
pub(crate) fn key(q: Quad, order: usize) -> Quad {
    match order {
        1 => [q[2], q[3], q[1], q[0]],
        2 => [q[3], q[1], q[2], q[0]],
        _ => [q[1], q[2], q[3], q[0]],
    }
}

#[inline]
fn before(a: Quad, b: Quad, inclusive: bool) -> bool {
    if a[0] != b[0] {
        a[0] < b[0]
    } else if a[1] != b[1] {
        a[1] < b[1]
    } else if a[2] != b[2] {
        a[2] < b[2]
    } else if inclusive {
        matching_bounds::upper_keeps(a[3], b[3])
    } else {
        a[3] < b[3]
    }
}

/// A strict key chain has no repeated row ID. Checking its length and ID
/// bounds also ensures that no physical row is missing.
pub(crate) enum IndexCheck {
    Valid,
    Length,
    RowId,
    Order,
}

#[inline]
pub(super) fn increasing(previous: Option<Quad>, current: Quad) -> bool {
    match previous {
        Some(previous) => before(previous, current, false),
        None => true,
    }
}

pub(crate) fn check_index(quads: &[Quad], index: &[u32], order: usize) -> IndexCheck {
    if index.len() != quads.len() {
        return IndexCheck::Length;
    }
    let mut previous = None;
    let mut position = 0;
    while position < index.len() {
        let row = index[position] as usize;
        if row >= quads.len() {
            return IndexCheck::RowId;
        }
        let current = key(quads[row], order);
        if !increasing(previous, current) {
            return IndexCheck::Order;
        }
        previous = Some(current);
        position += 1;
    }
    IndexCheck::Valid
}

#[inline]
fn probe(
    quads: &[Quad],
    permutation: &[u32],
    position: usize,
    bound: Quad,
    order: usize,
    inclusive: bool,
) -> bool {
    before(
        key(quads[permutation[position] as usize], order),
        bound,
        inclusive,
    )
}

/// Return the first position at which the predicate is false.
/// The base/size progression is the same as the existing Lean model.
fn partition(
    quads: &[Quad],
    permutation: &[u32],
    bound: Quad,
    order: usize,
    inclusive: bool,
) -> usize {
    let mut size = permutation.len();
    if size == 0 {
        return 0;
    }
    let mut base = 0;
    while size > 1 {
        let half = size / 2;
        let mid = base + half;
        if probe(quads, permutation, mid, bound, order, inclusive) {
            base = mid;
        }
        size -= half;
    }
    if probe(quads, permutation, base, bound, order, inclusive) {
        base + 1
    } else {
        base
    }
}

#[inline]
fn allows(want: Option<u32>, actual: u32) -> bool {
    match want {
        Some(value) => value == actual,
        None => true,
    }
}

#[inline]
pub(crate) fn is_asserted(asserted: &[u8], row: usize) -> bool {
    let byte = row / 8;
    byte < asserted.len() && (asserted[byte] & (1u8 << (row % 8))) != 0
}

#[inline]
fn visible(asserted: &[u8], row: usize, view: View) -> bool {
    match view {
        View::Closure => true,
        View::Asserted => is_asserted(asserted, row),
        View::Inferred => !is_asserted(asserted, row),
    }
}

#[inline]
fn eligible(query: Query, quad: Quad, asserted: &[u8], id: usize) -> bool {
    allows(query.subject, quad[1])
        && allows(query.predicate, quad[2])
        && allows(query.object, quad[3])
        && allows(query.graph, quad[0])
        && visible(asserted, id, query.view)
}

/// Iterator over matching physical Pack rows. Index order is preserved.
pub struct Matches<'a> {
    quads: &'a [Quad],
    pub(crate) permutation: &'a [u32],
    asserted: &'a [u8],
    cursor: usize,
    end: usize,
    query: Query,
}

impl Matches<'_> {
    /// Inspect one position in the remaining physical interval in constant
    /// time. A hidden row is a miss, not a request to find the next match.
    /// Does not change the iterator or expose an ineligible row.
    pub fn physical_at(&self, offset: usize) -> Option<(usize, Quad)> {
        if offset >= self.end - self.cursor {
            return None;
        }
        let id = self.permutation[self.cursor + offset] as usize;
        let row = self.quads[id];
        eligible(self.query, row, self.asserted, id).then_some((id, row))
    }
}

impl<'a> Matches<'a> {
    /// Check cooperatively between physical windows, including rejected rows.
    #[doc(hidden)]
    pub fn checked<E>(
        self,
        check: impl FnMut() -> Result<(), E>,
    ) -> impl Iterator<Item = Result<(usize, Quad), E>> {
        checked_rows(self, |matches| matches, check)
    }
}

impl Iterator for Matches<'_> {
    type Item = (usize, Quad);

    // The remaining index interval bounds all views. Graph and assertion
    // filters can discard rows, so the interval need not be the output size.
    fn size_hint(&self) -> (usize, Option<usize>) {
        (0, Some(self.end - self.cursor))
    }

    fn next(&mut self) -> Option<Self::Item> {
        while self.cursor < self.end {
            let id = self.permutation[self.cursor] as usize;
            self.cursor += 1;
            let q = self.quads[id];
            if eligible(self.query, q, self.asserted, id) {
                return Some((id, q));
            }
        }
        None
    }
}

type Triple = [u32; 3];

pub(crate) struct UnionTriples<'a> {
    matches: Matches<'a>,
    previous: Option<Triple>,
}

impl<'a> UnionTriples<'a> {
    pub(crate) fn new(matches: Matches<'a>) -> Self {
        Self {
            matches,
            previous: None,
        }
    }
}

#[inline]
fn same_triple(previous: Option<Triple>, current: Triple) -> bool {
    match previous {
        Some(previous) => {
            previous[0] == current[0] && previous[1] == current[1] && previous[2] == current[2]
        }
        None => false,
    }
}

impl Iterator for UnionTriples<'_> {
    type Item = Triple;

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            match self.matches.next() {
                Some((_, quad)) => {
                    let triple = [quad[1], quad[2], quad[3]];
                    if !same_triple(self.previous, triple) {
                        self.previous = Some(triple);
                        return Some(triple);
                    }
                }
                None => return None,
            }
        }
    }
}

const UNION_WINDOW: usize = 256;

/// Reuse the same union cursor inside physical windows. Both skipped view
/// rows and cross-graph duplicates use up space in the current window.
pub(crate) fn checked_union<E>(
    matches: Matches<'_>,
    check: impl FnMut() -> Result<(), E>,
) -> impl Iterator<Item = Result<Triple, E>> {
    checked_rows(
        UnionTriples::new(matches),
        |source| &mut source.matches,
        check,
    )
}

fn checked_rows<'a, I: Iterator, E>(
    mut source: I,
    physical: impl Fn(&mut I) -> &mut Matches<'a>,
    mut check: impl FnMut() -> Result<(), E>,
) -> impl Iterator<Item = Result<I::Item, E>> {
    let matches = physical(&mut source);
    let mut end = matches.end;
    matches.end = matches.cursor;
    std::iter::from_fn(move || {
        loop {
            if let Some(row) = source.next() {
                return Some(Ok(row));
            }
            let matches = physical(&mut source);
            if matches.cursor == end {
                return None;
            }
            if let Err(error) = check() {
                end = matches.cursor;
                return Some(Err(error));
            }
            matches.end = end.min(matches.cursor.saturating_add(UNION_WINDOW));
        }
    })
}

#[inline]
fn binding(opt: Option<u32>, default: u32) -> u32 {
    match opt {
        Some(v) => v,
        None => default,
    }
}

fn range(
    quads: &[Quad],
    permutation: &[u32],
    order: usize,
    a: Option<u32>,
    b: Option<u32>,
    c: Option<u32>,
) -> (usize, usize) {
    if a.is_none() {
        (0, permutation.len())
    } else {
        let low = [binding(a, 0), binding(b, 0), binding(c, 0), 0];
        let high = [
            binding(a, u32::MAX),
            binding(b, u32::MAX),
            binding(c, u32::MAX),
            u32::MAX,
        ];
        (
            partition(quads, permutation, low, order, false),
            partition(quads, permutation, high, order, true),
        )
    }
}

pub(crate) fn matching<'a>(
    quads: &'a [Quad],
    asserted: &'a [u8],
    spo: &'a [u32],
    pos: &'a [u32],
    osp: &'a [u32],
    query: Query,
) -> Matches<'a> {
    let order = index_selection::select_index(
        query.subject.is_some(),
        query.predicate.is_some(),
        query.object.is_some(),
    );
    let (permutation, a, b, c) = match order {
        1 => (pos, query.predicate, query.object, query.subject),
        2 => (osp, query.object, query.subject, query.predicate),
        _ => (spo, query.subject, query.predicate, query.object),
    };
    let (start, end) = range(quads, permutation, order, a, b, c);
    Matches {
        quads,
        permutation,
        asserted,
        cursor: start,
        end,
        query,
    }
}
