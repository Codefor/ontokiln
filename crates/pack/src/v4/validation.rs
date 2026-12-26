//! Cooperative final validation for a privately assembled Pack.
use super::{
    PackV4, Quad, VALIDATION_CHECK_ROWS,
    matching_kernel::{IndexCheck, increasing, is_asserted, key},
    provenance,
};
use anyhow::Result;

pub(super) fn sources(pack: &PackV4, check: &dyn Fn() -> Result<()>) -> Result<provenance::Check> {
    use provenance::Check;
    let offsets = &pack.source_offsets;
    let ids = &pack.source_ids;
    let n = offsets.len();
    if n == 0 || n - 1 != pack.quads.len() {
        return Ok(Check::Offsets);
    }
    let end = ids.len() as u64;
    if offsets[0] != 0 || offsets[n - 1] != end {
        return Ok(Check::Offsets);
    }
    let mut visited = 0usize;
    for row in 0..pack.quads.len() {
        if row.is_multiple_of(VALIDATION_CHECK_ROWS) {
            check()?;
        }
        let lo = offsets[row];
        let hi = offsets[row + 1];
        if lo > hi || hi > end {
            return Ok(Check::Range);
        }
        if lo != hi && !is_asserted(&pack.asserted, row) {
            return Ok(Check::InferredSources);
        }
        let mut previous = None;
        for &id in &ids[lo as usize..hi as usize] {
            if visited.is_multiple_of(VALIDATION_CHECK_ROWS) {
                check()?;
            }
            if id as usize >= pack.metadata.documents.len() {
                return Ok(Check::Document);
            }
            if previous.is_some_and(|last| last >= id) {
                return Ok(Check::Order);
            }
            previous = Some(id);
            visited += 1;
        }
    }
    Ok(Check::Valid)
}

fn index(
    quads: &[Quad],
    rows: &[u32],
    order: usize,
    check: &dyn Fn() -> Result<()>,
) -> Result<IndexCheck> {
    if rows.len() != quads.len() {
        return Ok(IndexCheck::Length);
    }
    let mut previous = None;
    for window in rows.chunks(VALIDATION_CHECK_ROWS) {
        check()?;
        for &row in window {
            let Some(&quad) = quads.get(row as usize) else {
                return Ok(IndexCheck::RowId);
            };
            let current = key(quad, order);
            if !increasing(previous, current) {
                return Ok(IndexCheck::Order);
            }
            previous = Some(current);
        }
    }
    Ok(IndexCheck::Valid)
}

pub(super) fn indexes(pack: &PackV4, check: &dyn Fn() -> Result<()>) -> Result<IndexCheck> {
    for (order, rows) in [&pack.spo, &pack.pos, &pack.osp].into_iter().enumerate() {
        match index(&pack.quads, rows, order, check)? {
            IndexCheck::Valid => {}
            error => return Ok(error),
        }
    }
    Ok(IndexCheck::Valid)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::v4::{DEFAULT_GRAPH, Document, Metadata, Statement};
    use std::cell::Cell;

    #[test]
    fn index_windows_keep_the_previous_key_and_check_before_each_window() {
        let quads: Vec<_> = (0..513).map(|i| [DEFAULT_GRAPH, i, 0, 0]).collect();
        let rows: Vec<_> = (0..513).collect();
        for order in 0..3 {
            let polls = Cell::new(0);
            let count = || {
                polls.set(polls.get() + 1);
                Ok(())
            };
            assert!(matches!(
                index(&quads, &rows, order, &count),
                Ok(IndexCheck::Valid)
            ));
            assert_eq!(polls.get(), 3);
            let mut duplicate = rows.clone();
            duplicate[256] = 255;
            assert!(matches!(
                index(&quads, &duplicate, order, &count),
                Ok(IndexCheck::Order)
            ));
            duplicate[256] = u32::MAX;
            assert!(matches!(
                index(&quads, &duplicate, order, &count),
                Ok(IndexCheck::RowId)
            ));
            assert!(matches!(
                index(&quads, &rows[..512], order, &count),
                Ok(IndexCheck::Length)
            ));
            let polls = Cell::new(0);
            let stopped = index(&quads, &duplicate, order, &|| {
                polls.set(polls.get() + 1);
                anyhow::ensure!(polls.get() < 2, "index window stopped");
                Ok(())
            });
            assert_eq!(stopped.err().unwrap().to_string(), "index window stopped");
            assert_eq!(polls.get(), 2);
        }
    }

    #[test]
    fn one_long_provenance_span_checks_source_ids_and_keeps_strict_order() {
        let mut metadata = Metadata::new("no-rules-v1", true);
        metadata.documents = (0..513)
            .map(|i| Document {
                document_id: format!("source-{i}"),
                format: "ntriples".into(),
                sha256: String::new(),
                base_iri: None,
            })
            .collect();
        let mut pack = PackV4::from_statements(
            vec!["<urn:t>".into()],
            vec![Statement {
                quad: [DEFAULT_GRAPH, 0, 0, 0],
                asserted: true,
                sources: (0..513).collect(),
            }],
            metadata,
        )
        .unwrap();
        let polls = Cell::new(0);
        let stopped = sources(&pack, &|| {
            polls.set(polls.get() + 1);
            anyhow::ensure!(polls.get() < 3, "source ID window stopped");
            Ok(())
        });
        assert_eq!(stopped.unwrap_err().to_string(), "source ID window stopped");
        assert_eq!(polls.get(), 3);
        pack.source_ids[256] = 255;
        assert_eq!(
            sources(&pack, &|| Ok(())).unwrap(),
            provenance::Check::Order
        );
        pack.source_ids[256] = 513;
        assert_eq!(
            sources(&pack, &|| Ok(())).unwrap(),
            provenance::Check::Document
        );
    }

    #[test]
    fn controlled_builder_rejects_stop_after_all_index_construction() {
        let terms = (0..24).map(|i| format!("<urn:t{i:02}>")).collect();
        let rows = (0..513).map(|i| Statement {
            quad: [DEFAULT_GRAPH, i / 24, 0, i % 24],
            asserted: true,
            sources: vec![],
        });
        // Four dense row windows and three counter windows precede the
        // original gate and the first two final validation windows.
        let stop = 9 + 7;
        let polls = Cell::new(0);
        let result = PackV4::from_sorted_statements_checked(
            terms,
            rows,
            Metadata::new("no-rules-v1", true),
            &|| {
                polls.set(polls.get() + 1);
                anyhow::ensure!(polls.get() < stop, "final validation stopped");
                Ok(())
            },
        );
        assert_eq!(
            result.err().unwrap().to_string(),
            "final validation stopped"
        );
        assert_eq!(polls.get(), stop);
    }
}
