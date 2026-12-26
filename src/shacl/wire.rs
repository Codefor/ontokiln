//! Retain bounded serialized violations between evaluation and output.
use super::{ValidationRow, compare_report_rows, first_report_focus, profile, report};
use crate::rdf_graph::check_scope;
use anyhow::Result;
use ontokiln_reasoner::v4::controlled::Execution;
use serde_json::{
    Value,
    value::{RawValue, to_raw_value},
};
use std::cmp::Ordering;

const COMPACT_BYTES: usize = 4096;
const COMPACT_DEPTH: usize = 4;

#[derive(serde::Serialize)]
#[serde(untagged)]
pub(crate) enum WireViolation {
    Compact(Box<RawValue>),
    Tree(Value),
}

fn charge(remaining: &mut usize, bytes: usize) -> bool {
    let Some(after) = remaining.checked_sub(bytes) else {
        return false;
    };
    *remaining = after;
    true
}

fn string_bound(text: &str) -> usize {
    text.len().saturating_mul(6).saturating_add(2)
}

fn fits(row: &Value, depth: usize, remaining: &mut usize) -> bool {
    if depth == 0 {
        return false;
    }
    match row {
        Value::Null => charge(remaining, 4),
        Value::Bool(_) => charge(remaining, 5),
        Value::String(text) => charge(remaining, string_bound(text)),
        Value::Array(rows) => {
            charge(remaining, 2)
                && rows
                    .iter()
                    .all(|part| charge(remaining, 1) && fits(part, depth - 1, remaining))
        }
        Value::Object(fields) => {
            charge(remaining, 2)
                && fields.iter().all(|(key, part)| {
                    charge(remaining, string_bound(key).saturating_add(2))
                        && fits(part, depth - 1, remaining)
                })
        }
        // Value equality treats -0.0 as 0.0 even though their bytes differ.
        Value::Number(_) => false,
    }
}

impl WireViolation {
    fn bounded(row: Value) -> Result<Self> {
        let mut remaining = COMPACT_BYTES;
        if fits(&row, COMPACT_DEPTH, &mut remaining) {
            return Ok(Self::Compact(to_raw_value(&row)?));
        }
        Ok(Self::Tree(row))
    }
}

impl ValidationRow for WireViolation {
    fn prepare(rows: Vec<Value>, scope: Option<&Execution<'_>>) -> Result<Vec<Self>> {
        rows.into_iter()
            .map(|row| {
                check_scope(scope)?;
                Self::bounded(row)
            })
            .collect()
    }
}

fn compare_compact(left: &RawValue, right: &Value, scratch: &mut Vec<u8>) -> Ordering {
    let encoded = left.get().as_bytes();
    scratch.clear();
    if let Some(focus) = first_report_focus(right) {
        scratch.extend_from_slice(b"{\"focus_node\":");
        serde_json::to_writer(&mut *scratch, focus).expect("JSON value written to a vector");
        if !encoded.starts_with(scratch) && !scratch.starts_with(encoded) {
            return encoded.cmp(scratch);
        }
        scratch.clear();
    }
    serde_json::to_writer(&mut *scratch, right).expect("JSON value written to a vector");
    encoded.cmp(scratch)
}

impl report::Row for WireViolation {
    fn extend(rows: &mut Vec<Self>, more: Vec<Self>) {
        rows.extend(more);
    }

    fn sort(rows: &mut Vec<Self>) {
        profile::begin_report();
        let mut compare_trees = compare_report_rows();
        let mut scratch = Vec::new();
        rows.sort_by(|left, right| match (left, right) {
            (Self::Compact(a), Self::Compact(b)) => a.get().cmp(b.get()),
            (Self::Tree(a), Self::Tree(b)) => compare_trees(a, b),
            (Self::Compact(a), Self::Tree(b)) => compare_compact(a, b, &mut scratch),
            (Self::Tree(a), Self::Compact(b)) => compare_compact(b, a, &mut scratch).reverse(),
        });
    }

    fn dedup(rows: &mut Vec<Self>) {
        rows.dedup_by(|left, right| match (left, right) {
            (Self::Compact(a), Self::Compact(b)) => a.get() == b.get(),
            (Self::Tree(a), Self::Tree(b)) => a == b,
            // Preserve structural equality at a mixed boundary. Only the
            // bounded side is decoded.
            (Self::Compact(a), Self::Tree(b)) | (Self::Tree(b), Self::Compact(a)) => {
                serde_json::from_str::<Value>(a.get()).expect("serialized compact violation") == *b
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use report::Row;
    use serde_json::json;

    #[test]
    fn compact_rows_bound_worst_case_escaping() {
        let room = (COMPACT_BYTES - 2) / 6;
        let fits = json!("\0".repeat(room));
        let ignores_escape_growth = json!("\0".repeat(room + 1));
        let WireViolation::Compact(encoded) = WireViolation::bounded(fits.clone()).unwrap() else {
            panic!("the last fitting string must compact");
        };
        assert_eq!(encoded.get().as_bytes(), serde_json::to_vec(&fits).unwrap());
        assert!(encoded.get().len() <= COMPACT_BYTES);
        assert!(matches!(
            WireViolation::bounded(ignores_escape_growth).unwrap(),
            WireViolation::Tree(_)
        ));
        assert!(matches!(
            WireViolation::bounded(json!([[[["x"]]]])).unwrap(),
            WireViolation::Tree(_)
        ));
    }

    #[test]
    fn compact_and_retained_rows_share_value_order_and_deduplication() {
        let small = json!({"focus_node": "字", "path": null, "via": [{"focus_term": "x\n"}]});
        let wide = json!({"focus_node": "middle", "message": "x".repeat(COMPACT_BYTES)});
        let same_focus = json!({"focus_node": "字", "shape_ref": "a".repeat(COMPACT_BYTES)});
        let negative = json!({"focus_node": "first", "number": -0.0});
        let positive = json!({"focus_node": "first", "number": 0.0});
        assert_eq!(negative, positive);
        assert_ne!(negative.to_string(), positive.to_string());
        let source = vec![
            small.clone(),
            positive,
            wide.clone(),
            negative,
            same_focus,
            small,
            wide,
        ];
        let mut expected = source.clone();
        <Value as report::Row>::sort(&mut expected);
        <Value as report::Row>::dedup(&mut expected);
        let mut observed = WireViolation::prepare(source, None).unwrap();
        assert_eq!(
            observed
                .iter()
                .filter(|row| matches!(row, WireViolation::Compact(_)))
                .count(),
            2
        );
        WireViolation::sort(&mut observed);
        WireViolation::dedup(&mut observed);
        assert_eq!(expected.len(), 4);
        assert_eq!(
            serde_json::to_vec(&observed).unwrap(),
            serde_json::to_vec(&expected).unwrap()
        );
    }
}
