//! Compact sorted statements in a single pass, keeping the current run
//! until every assertion and document of the quad has been seen.
use super::{Quad, Statement};

pub(super) fn statement_key(row: &Statement) -> Quad {
    row.quad
}

pub(super) struct Columns {
    pub quads: Vec<Quad>,
    pub flags: Vec<bool>,
    pub offsets: Vec<u64>,
    pub ids: Vec<u32>,
}

pub(super) trait Input {
    fn take_next(&mut self) -> Option<Statement>;
    fn equal(a: &Quad, b: &Quad) -> bool;
    fn extend(to: &mut Vec<u32>, from: Vec<u32>);
    fn sort(ids: &mut Vec<u32>);
    fn dedup(ids: &mut Vec<u32>);
}

impl<I: Iterator<Item = Statement>> Input for I {
    fn take_next(&mut self) -> Option<Statement> {
        self.next()
    }
    fn equal(a: &Quad, b: &Quad) -> bool {
        a == b
    }
    fn extend(to: &mut Vec<u32>, from: Vec<u32>) {
        to.extend(from);
    }
    fn sort(ids: &mut Vec<u32>) {
        ids.sort_unstable();
    }
    fn dedup(ids: &mut Vec<u32>) {
        ids.dedup();
    }
}

fn emit<I: Input>(columns: &mut Columns, mut row: Statement) {
    columns.quads.push(row.quad);
    columns.flags.push(row.asserted);
    I::sort(&mut row.sources);
    I::dedup(&mut row.sources);
    I::extend(&mut columns.ids, row.sources);
    columns.offsets.push(columns.ids.len() as u64);
}

pub(super) fn compact<I: Input>(mut rows: I, mut columns: Columns) -> Columns {
    columns.offsets.push(0);
    let Some(mut pending) = rows.take_next() else {
        return columns;
    };
    while let Some(row) = rows.take_next() {
        if I::equal(&pending.quad, &row.quad) {
            pending.asserted |= row.asserted;
            I::extend(&mut pending.sources, row.sources);
        } else {
            emit::<I>(&mut columns, pending);
            pending = row;
        }
    }
    emit::<I>(&mut columns, pending);
    columns
}
