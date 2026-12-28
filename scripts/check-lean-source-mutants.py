"""Require Lean to reject incompatible changes to current production Rust."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess

from spec_matrix import check_chain_failure, check_charge_failure, check_failed_goal, check_pull_failure

cases = {
    "api-validate-embedded-window": (
        "src/engine.rs",
        ".checked_union_triples(None, None, None, view, &mut check)",
        ".checked_union_triples(None, None, None, view, || Ok(()))",
    ),
    "api-validate-embedded-before-set": (
        "src/engine.rs",
        "        check()?;\n        rows.into_iter().collect()",
        "        rows.into_iter().collect()",
    ),
    "api-validate-embedded-admission-view": (
        "src/shacl.rs",
        "pack.matching(None, Some(predicate), None, None, targets::data_view())",
        "pack.matching(None, Some(predicate), None, None, ontokiln_pack::v4::View::Asserted)",
    ),
    "api-validate-embedded-admission-tail": (
        "src/shacl.rs",
        "if offset == MAX_ADMISSION_PROBES\n            || (!supported_shapes_predicate",
        "if offset == MAX_ADMISSION_PROBES { return Ok(()); }\n        if (!supported_shapes_predicate",
    ),
    "api-validate-shape-row-head": (
        "src/shacl.rs",
        "for row in shapes.outgoing(subject) {",
        "for row in shapes.outgoing(subject).skip(1) {",
    ),
    "api-validate-embedded-shape-closure": (
        "src/shacl/shapes.rs",
        "let view = targets::data_view();",
        "let view = ontokiln_pack::v4::View::Asserted;",
    ),
    "api-validate-embedded-shape-window": (
        "src/shacl/shapes.rs",
        "pack.checked_union_triples(s, p, o, view, move || scope.check())",
        "pack.checked_union_triples(s, p, o, view, move || { let _ = scope; Ok::<(), std::io::Error>(()) })",
    ),
    "api-validate-embedded-shape-cache-bound": (
        "src/shacl/shapes.rs",
        ".is_none_or(|upper| upper > OBJECT_WINDOW)",
        ".is_none_or(|upper| upper < OBJECT_WINDOW)",
    ),
    "api-validate-native-publication": (
        "src/shacl.rs",
        "crate::rdf_graph::check_scope(scope)?;\n        Self::graph(self.ready.get_or_init",
        "crate::rdf_graph::check_scope(None)?;\n        Self::graph(self.ready.get_or_init",
    ),
    "api-validate-native-wait": (
        "src/shacl.rs",
        "Err(TryLockError::WouldBlock) => std::thread::sleep(Duration::from_millis(1)),",
        "Err(TryLockError::WouldBlock) => return Ok(self.building.lock().unwrap_or_else(PoisonError::into_inner)),",
    ),
    "api-validate-focus-kind": (
        "src/rdf_graph.rs",
        "matches!(plan.query, spargebra::Query::Select { .. }),",
        "matches!(plan.query, spargebra::Query::Select { .. } | spargebra::Query::Ask { .. }),",
    ),
    "api-validate-schema-directory-lock": (
        "src/shacl.rs",
        "let slot = {\n            let mut directory = Self::lock(&self.configuration, scope)?;\n"
        "            isolation::fetch(&mut *directory, key.to_owned(), shape.to_owned(), || {\n"
        "                Ok::<_, anyhow::Error>(SchemaSlot::default())\n"
        "            })?\n        };",
        "let mut directory = Self::lock(&self.configuration, scope)?;\n"
        "        let slot = isolation::fetch(&mut *directory, key.to_owned(), shape.to_owned(), || {\n"
        "            Ok::<_, anyhow::Error>(SchemaSlot::default())\n"
        "        })?;",
    ),
    "api-validate-core-stop": (
        "src/rdf_graph.rs",
        "pack.checked_union_triples(Some(subject), predicate, None, view, || scope.check())",
        "pack.checked_union_triples(Some(subject), predicate, None, view, || { let _ = scope; Ok::<(), std::io::Error>(()) })",
    ),
    "api-validate-composed-focus": (
        "src/shacl.rs",
        "violations.extend(self.evaluate(&child, node)?);",
        "violations.extend(self.evaluate(&child, focus)?);",
    ),
    "api-validate-prepared-path-shape": (
        "src/shacl.rs",
        "if let Some(path) = self.paths.get(shape) {",
        "if let Some(path) = self.paths.values().next() {",
    ),
    "api-validate-composed-forward": (
        "src/shacl.rs",
        "violations.extend(self.evaluate(&child, node)?);",
        "let _ = self.evaluate(&child, node)?;",
    ),
    "api-validate-composed-cache": (
        "src/shacl.rs",
        "self.cache.insert(key, result.clone());",
        "self.cache.insert(key, Vec::new());",
    ),
    "api-validate-nested-term": (
        "src/shacl.rs",
        'row["value_term"] = json!(node);',
        'row["value_term"] = json!(value(node));',
    ),
    "api-validate-nested-node": (
        "src/shacl.rs",
        'value_violation("NodeConstraintComponent", node)',
        'violation("NodeConstraintComponent")',
    ),
    "api-validate-nested-not": (
        "src/shacl.rs",
        'value_violation("NotConstraintComponent", node)',
        'value_violation("NotConstraintComponent", focus)',
    ),
    "api-validate-nested-group": (
        "src/shacl.rs",
        'value_violation(component, node)',
        'violation(component)',
    ),
    "api-validate-logic-names": (
        "src/shacl.rs",
        """if (member.starts_with('<') || member.starts_with("_:"))""",
        'if member.starts_with("_:")',
    ),
    "api-validate-logic-values": (
        "src/shacl.rs",
        'let logical_lists = ["and", "or", "xone"]',
        'let logical_lists = ["and", "or", "xone", "in"]',
    ),
    "api-validate-logic-xone": (
        "src/shacl.rs",
        '("xone", "XoneConstraintComponent", Logical::ExactlyOne)',
        '("xone", "XoneConstraintComponent", Logical::Any)',
    ),
    "constraint-logic-early": (
        "src/shacl/constraints.rs",
        "match scan(children, false, check)",
        "match scan(children, true, check)",
    ),
    "constraint-logic-invert": (
        "src/shacl/constraints.rs",
        "Ok(!failed(kind, children.len(), passed))",
        "Ok(failed(kind, children.len(), passed))",
    ),
    "api-validate-visit-key": (
        "src/shacl.rs",
        "(shape.to_owned(), focus.to_owned())",
        "(shape.to_owned(), shape.to_owned())",
    ),
    "api-validate-visit-depth": (
        "src/shacl.rs",
        "key, self.max_depth, self.visits, self.work_budget",
        "key, self.work_budget, self.visits, self.max_depth",
    ),
    "api-validate-distinct-visit-child": (
        "src/shacl.rs",
        "|| !simple(child)",
        "|| false",
    ),
    "api-validate-compiled-shape-label": (
        "src/shacl.rs",
        "text == shape || text == value(shape)",
        "text != shape && text != value(shape)",
    ),
    "api-validate-projected-native-component": (
        "src/shacl.rs",
        "for component in shape.components() {",
        "for component in shape.components().iter().skip(1) {",
    ),
    "api-validate-projected-value-object": (
        "src/shacl.rs",
        "                objects.insert(object);",
        "                let _ = object;",
    ),
    "api-validate-projected-value-subject": (
        "src/shacl.rs",
        "let entry = subject.then(|| (focus.clone(), FocusNodes::new(objects)));",
        "let entry = Some((focus.clone(), FocusNodes::new(objects)));",
    ),
    "api-validate-native-literal-spellings": (
        "src/shacl.rs",
        "for spelling in spellings {",
        "for spelling in spellings.iter().take(1) {",
    ),
    "api-validate-native-report-lexical-window": (
        "src/shacl.rs",
        "if lexical_index.is_multiple_of(window) {",
        "if false && lexical_index.is_multiple_of(window) {",
    ),
    "api-validate-native-report-emit-window": (
        "src/shacl.rs",
        "if rows.len().is_multiple_of(window) {",
        "if false && rows.len().is_multiple_of(window) {",
    ),
    "api-validate-native-report-short-values": (
        "src/shacl.rs",
        "let short = values.len() <= 10 && report.len() <= 10;",
        "let short = report.len() <= 10;",
    ),
    "api-validate-native-report-short-entry": (
        "src/shacl.rs",
        "if short && !report.is_empty() {",
        "if false && short && !report.is_empty() {",
    ),
    "api-validate-original-value-window": (
        "src/shacl.rs",
        "if lexical_offset == 0 {",
        "if false && lexical_offset == 0 {",
    ),
    "api-validate-original-value-finish": (
        "src/shacl.rs",
        "if checked_lexical {",
        "if false && checked_lexical {",
    ),
    "api-validate-original-value-display": (
        "src/shacl.rs",
        "result[\"value\"] = Value::String(text);",
        "result[\"value\"] = Value::String(node.to_owned());",
    ),
    "api-validate-language-window": (
        "src/shacl.rs",
        "let values_per_window = 256 / ranges.len().max(1);",
        "let values_per_window = 256;",
    ),
    "api-validate-language-finish": (
        "src/shacl.rs",
        "        // No partially assembled language report escapes on stop.\n        crate::rdf_graph::check_scope(scope)?;",
        "        let _ = scope;",
    ),
    "api-validate-language-prefix": (
        "src/shacl.rs",
        "suffix.starts_with('-')",
        "!suffix.is_empty()",
    ),
    "constraint-visit-save": (
        "src/shacl/budget.rs",
        "ctx.save(key, rows);",
        "let _ = (key, rows);",
    ),
    "constraint-visit-cycle": (
        "src/shacl/budget.rs",
        "return Err(C::reject(Stop::Cycle));",
        "return Err(C::reject(Stop::Work));",
    ),
    "constraint-visit-unwind": (
        "src/shacl/budget.rs",
        "ctx.leave(&key);",
        "if result.is_ok() { ctx.leave(&key); }",
    ),
    "constraint-visit-charge": (
        "src/shacl/budget.rs",
        "ctx.charge(next);",
        "ctx.charge(visits);",
    ),
    "api-validate-focus-term": (
        "src/shacl.rs",
        '"focus_term": focus,',
        '"focus_term": value(focus),',
    ),
    "api-validate-value-term": (
        "src/shacl.rs",
        'report["value_term"] = json!(node);',
        'report["value_term"] = json!(value(node));',
    ),
    "api-dataset-select-blank": (
        "crates/reasoner/src/v4.rs",
        "visit([s, p, o])?;",
        "if !matches!(s, Term::BlankNode(_)) { visit([s, p, o])?; }",
    ),
    "rule-admission-size": (
        "crates/compiler/src/v4_materialize/rule_admission.rs",
        "!rule_contract::body_size(rule.body_len())",
        "rule_contract::body_size(rule.body_len())",
    ),
    "rule-plan-arity": (
        "crates/compiler/src/v4_materialize/rule_plan.rs",
        "variables: slots.len(),",
        "variables: 0,",
    ),
    "rule-plan-body": (
        "crates/compiler/src/v4_materialize/rule_plan.rs",
        "let mut rows = Vec::new();\n    let mut i = 0;",
        "let mut rows = Vec::new();\n    let mut i = 1;",
    ),
    "rule-batch-start": (
        "crates/compiler/src/v4_materialize/rule_batch.rs",
        "let mut i = 0;",
        "let mut i = 1;",
    ),
    "rule-batch-error": (
        "crates/compiler/src/v4_materialize/rule_batch.rs",
        "Err(error) => return Err(error),",
        "Err(_) => return Ok(output),",
    ),
    "rule-canonical": (
        "crates/compiler/src/v4_materialize/rule_text.rs",
        "Ok(C::emit(&term))",
        "Ok(C::copy(value))",
    ),
    "rule-text-column": (
        "crates/compiler/src/v4_materialize/rule_text.rs",
        "Place::Predicate, cells[2], default",
        "Place::Object, cells[2], default",
    ),
    "rule-text-token": (
        "crates/compiler/src/v4_materialize/rule_text.rs",
        "rule_ir::Token::Variable(value)",
        "rule_ir::Token::Constant(value)",
    ),
    "bucket-append-row": (
        "crates/compiler/src/v4_materialize/buckets.rs",
        "self.entry_or_default(key).push(row);",
        "self.entry_or_default(key).push(0);",
    ),
    "bucket-existing": (
        "crates/compiler/src/v4_materialize/buckets.rs",
        "Some(ids) => ids,",
        "Some(_) => &[],",
    ),
    "rule-quoted": (
        "crates/compiler/src/v4_materialize/rule_ir.rs",
        "kind == b'I' || kind == b'B'",
        "kind != b'L'",
    ),
    "rule-subject": (
        "crates/compiler/src/v4_materialize/head.rs",
        "!filters::holds(filters::Check::Resource, filters::kind_at(kinds, s))",
        "filters::kind_at(kinds, s) == b'L'",
    ),
    "rule-filter": (
        "crates/compiler/src/v4_materialize/filters.rs",
        "Check::Resource => tag == b'I' || tag == b'B',",
        "Check::Resource => tag == b'I' || tag == b'L',",
    ),
    "rule-head": (
        "crates/compiler/src/v4_materialize/head.rs",
        "filters::kind_at(kinds, p) != b'I'",
        "filters::kind_at(kinds, p) != b'B'",
    ),
    "rule-pivot": (
        "crates/compiler/src/v4_materialize/join.rs",
        "if index == pivot { delta } else { all }",
        "if index != pivot { delta } else { all }",
    ),
    "rule-all-pivots": (
        "crates/compiler/src/v4_materialize/join.rs",
        "let mut pivot = 0;",
        "let mut pivot = 1;",
    ),
    "rule-join-rollback": (
        "crates/compiler/src/v4_materialize/join.rs",
        "undo(trail, env);",
        "undo([None, trail[1], trail[2], trail[3]], env);",
    ),
    "rule-seed": (
        "crates/compiler/src/v4_materialize/frontier.rs",
        "if known.insert(q) {",
        "if !known.insert(q) {",
    ),
    "rule-fresh": (
        "crates/compiler/src/v4_materialize/frontier.rs",
        "if !known.contains(q) {",
        "if known.contains(q) {",
    ),
    "rule-round": (
        "crates/compiler/src/v4_materialize/saturation.rs",
        "let mut i = 0;\n    while i < program.len()",
        "let mut i = 1;\n    while i < program.len()",
    ),
    "rule-silent-error": (
        "crates/compiler/src/v4_materialize/saturation.rs",
        "error => return error,",
        "Status::InvalidKind => return Status::Done,\n            error => return error,",
    ),
    "rule-frontier": (
        "crates/compiler/src/v4_materialize/saturation.rs",
        "delta = Some(upcoming);",
        "let _ = upcoming;\n            delta = Some(IndexedRelation::new());",
    ),
    "rule-slot-plan": (
        "crates/compiler/src/v4_materialize/slot_plan.rs",
        ".is_none()",
        ".is_some()",
    ),
    "rule-head-admission": (
        "crates/compiler/src/v4_materialize/rule_contract.rs",
        "&& head_is_bound(&rule.head, &rule.body)",
        "&& !head_is_bound(&rule.head, &rule.body)",
    ),
    "bitmap-encode": (
        "crates/pack/src/v4/bitmap.rs",
        "if flags[cursor] {",
        "if !flags[cursor] {",
    ),
    "bitmap-padding": (
        "crates/pack/src/v4/bitmap.rs",
        "bytes[count - 1] >> remainder != 0",
        "bytes[count - 1] >> remainder == 0",
    ),
    "provenance-duplicate": (
        "crates/pack/src/v4/provenance.rs",
        "ids[cursor - 1] >= id",
        "ids[cursor - 1] > id",
    ),
    "provenance-inferred": (
        "crates/pack/src/v4/provenance.rs",
        "&& !is_asserted(asserted, row)",
        "&& is_asserted(asserted, row)",
    ),
    "bucket-insert": (
        "crates/compiler/src/v4_materialize/relation.rs",
        "self.by_s.append(keys.subject, row);",
        "self.by_s.append(keys.predicate, row);",
    ),
    "bucket-read": (
        "crates/compiler/src/v4_materialize/relation.rs",
        "Key::Predicate(p) => Some(self.by_p.lookup(p)),",
        "Key::Predicate(p) => Some(self.by_s.lookup(p)),",
    ),
    "bucket-key": (
        "crates/compiler/src/v4_materialize/bucket_key.rs",
        "Key::SubjectPredicate(s, p),",
        "Key::SubjectPredicate(p, s),",
    ),
    "dictionary": (
        "crates/pack/src/v4/dictionary.rs",
        "if stored[i] != emitted[i] {",
        "if stored[i] == emitted[i] {",
    ),
    "binding": (
        "crates/compiler/src/v4_materialize/binding.rs",
        "Some(id) => {\n                if id == expected {",
        "Some(id) => {\n                if id != expected {",
    ),
    "candidate": (
        "crates/compiler/src/v4_materialize/candidates.rs",
        "self.cursor += 1;",
        "self.cursor += 2;",
    ),
    "rollback": (
        "crates/compiler/src/v4_materialize/binding.rs",
        "clear(env, variable, None);",
        "clear(env, variable, Some(0));",
    ),
    "frozen-digest": (
        "crates/compiler/src/v4/frozen_input.rs",
        "!D::same_digest(&D::digest(bytes), expected)",
        "D::same_digest(&D::digest(bytes), expected)",
    ),
    "frozen-observed-digest": (
        "crates/compiler/src/v4/frozen_input.rs",
        "!D::same_digest(observed, expected)",
        "D::same_digest(observed, expected)",
    ),
    "frozen-base": (
        "crates/compiler/src/v4/frozen_input.rs",
        "matches!(syntax, Syntax::Turtle | Syntax::TriG)",
        "matches!(syntax, Syntax::Turtle | Syntax::TriG | Syntax::NTriples)",
    ),
    "rule-filter-name": (
        "crates/compiler/src/v4_materialize/rule_ir.rs",
        "Some(Check::Iri)",
        "Some(Check::Literal)",
    ),
    "rule-fresh-id": (
        "crates/compiler/src/v4_materialize/rule_ir.rs",
        "!Eq::same(id, empty) && ids.insert(id)",
        "!Eq::same(id, empty) && !ids.insert(id)",
    ),
    "blank-scope": (
        "crates/compiler/src/v4/blank_scope.rs",
        "decimal(&mut out, document);",
        "decimal(&mut out, ordinal);",
    ),
    "rule-atom-frame": (
        "crates/compiler/src/v4_materialize/rule_ir.rs",
        "3 => Some([default, terms[0], terms[1], terms[2]])",
        "3 => Some([terms[0], default, terms[1], terms[2]])",
    ),
    "rule-atom-encoding": (
        "crates/compiler/src/v4_materialize/rule_ir.rs",
        "Some([g, s, p, o])",
        "Some([g, o, p, s])",
    ),
    "manifest-digest": (
        "src/artifact/binding.rs",
        "!F::same_digest(&F::digest(snapshot), expected_digest)",
        "F::same_digest(&F::digest(snapshot), expected_digest)",
    ),
    "manifest-metadata": (
        "src/artifact/binding.rs",
        "if F::same_metadata(&metadata, expected_metadata)",
        "if !F::same_metadata(&metadata, expected_metadata)",
    ),
    "ids-intern": (
        "crates/compiler/src/v4/source_ids.rs",
        "map.get_or_insert(term, next as u32)",
        "map.get_or_insert(term, 0)",
    ),
    "ids-slot": (
        "crates/compiler/src/v4/source_ids.rs",
        "word.local, size - 1",
        "word.local, size",
    ),
    "ids-text": (
        "crates/compiler/src/v4/source_ids.rs",
        "!table.last_is(&word.text)",
        "table.last_is(&word.text)",
    ),
    "ids-source": (
        "crates/compiler/src/v4/source_ids.rs",
        "columns.repeat(document, rows.len());",
        "columns.repeat(0, rows.len());",
    ),
    "compact-last": (
        "crates/pack/src/v4/compile_rows.rs",
        "emit::<I>(&mut columns, pending);\n    columns",
        "columns",
    ),
    "compact-flag": (
        "crates/pack/src/v4/compile_rows.rs",
        "pending.asserted |= row.asserted;",
        "pending.asserted &= row.asserted;",
    ),
    "compact-offset": (
        "crates/pack/src/v4/compile_rows.rs",
        "columns.ids.len() as u64",
        "columns.quads.len() as u64",
    ),
    "compact-merge": (
        "crates/pack/src/v4/compile_rows.rs",
        "if I::equal(&pending.quad, &row.quad)",
        "if !I::equal(&pending.quad, &row.quad)",
    ),
    "frame-magic": (
        "crates/pack/src/v4/frame.rs",
        "C::part(bytes, 0, 8)",
        "C::part(bytes, 1, 8)",
    ),
    "frame-length": (
        "crates/pack/src/v4/frame.rs",
        "size != body.len() as u64",
        "size == body.len() as u64",
    ),
    "frame-checksum": (
        "crates/pack/src/v4/frame.rs",
        "!C::matches(body,",
        "C::matches(body,",
    ),
    "frame-digest": (
        "crates/pack/src/v4/frame.rs",
        "temp.send(Event::Digest(body))?;",
        "temp.send(Event::Bytes(body))?;",
    ),
    "frame-install": (
        "crates/pack/src/v4/frame.rs",
        "temp.send(Event::SyncFile)?;",
        "temp.send(Event::InstallNoReplace)?;",
    ),
    "frame-dir": (
        "crates/pack/src/v4/frame.rs",
        "temp.send(Event::SyncDirectory)",
        "temp.send(Event::SyncFile)",
    ),
    "body-count": (
        "crates/pack/src/v4/body.rs",
        "out.number(fields.strings.len());",
        "out.number(fields.metadata.len());",
    ),
    "body-write": (
        "crates/pack/src/v4/body.rs",
        "out.ids(fields.spo);",
        "out.ids(fields.pos);",
    ),
    "body-bitmap": (
        "crates/pack/src/v4/body.rs",
        "bitmap: input.bytes(count.div_ceil(8))?,",
        "bitmap: input.bytes(count)?,",
    ),
    "body-index": (
        "crates/pack/src/v4/body.rs",
        "pos: input.ids(count)?,",
        "pos: input.ids(sources)?,",
    ),
    "body-sources": (
        "crates/pack/src/v4/body.rs",
        "source_offsets: input.offsets(count + 1)?,",
        "source_offsets: input.offsets(count)?,",
    ),
    "body-gate": (
        "crates/pack/src/v4/body.rs",
        "input.check(terms, count, sources, strings, metadata)?;",
        "input.check(terms, count, sources, metadata, strings)?;",
    ),
    "policy-language": (
        "crates/reasoner/src/parameters/policy.rs",
        "!(language && datatype)",
        "!(language || datatype)",
    ),
    "policy-literal": (
        "crates/reasoner/src/parameters/policy.rs",
        "Slot::Subject | Slot::Iri => !literal,",
        "Slot::Subject | Slot::Iri => literal,",
    ),
    "policy-used": (
        "crates/reasoner/src/parameters/policy.rs",
        "used == supplied",
        "used <= supplied",
    ),
    "policy-width": (
        "crates/reasoner/src/parameters/policy.rs",
        "rows[i].len() != width",
        "rows[i].len() > width",
    ),
    "policy-values": (
        "crates/reasoner/src/parameters/policy.rs",
        "B::parse(t)",
        "binder.template(B::parse(t)?)",
    ),
    "policy-conflict": (
        "crates/reasoner/src/parameters/policy.rs",
        "if !B::empty(&slot) {",
        "if B::empty(&slot) {",
    ),
    "query-mode": (
        "src/query/request.rs",
        "Kind::Ask => matches!(mode, Mode::Public),",
        "Kind::Ask => matches!(mode, Mode::Derived),",
    ),
    "query-dataset": (
        "src/query/request.rs",
        "if dataset {",
        "if !dataset {",
    ),
    "query-iri-whitespace": (
        "src/query/request.rs",
        """if byte <= b' ' || matches!(byte, b'"' | b'<' | b'^' | b'`' | b'{' | b'|' | b'}') {""",
        "if byte <= b' ' {",
    ),
    "query-comment-cr": (
        "src/query/request.rs",
        "byte == b'\\n' || byte == b'\\r'",
        "byte == b'\\n'",
    ),
    "query-local": (
        "src/query/request.rs",
        "&& !token.qualified(source)",
        "&& token.qualified(source)",
    ),
    "api-prepare-local-id": (
        "crates/compiler/src/v4.rs",
        "self.mappings[document][local as usize] = id;",
        "self.mappings[document][local as usize] = local;",
    ),
    "api-prepare-documents": (
        "crates/compiler/src/v4.rs",
        ".map(|parsed| parsed.document.clone())",
        ".rev().map(|parsed| parsed.document.clone())",
    ),
    "api-prepare-repeat": (
        "crates/compiler/src/v4.rs",
        "std::iter::repeat_n(document, count)",
        "std::iter::repeat_n(document.saturating_sub(1), count)",
    ),
    "api-prepare-pairing": (
        "crates/compiler/src/v4.rs",
        "source_offsets: Vec::new(),\n        source_ids,",
        "source_offsets: Vec::new(),\n        source_ids: source_ids.into_iter().rev().collect(),",
    ),
    "api-prepare-digest": (
        "crates/compiler/src/v4.rs",
        "source.base_iri.clone(),\n        &source.expected_sha256,",
        "source.base_iri.clone(),\n        &source.document_id,",
    ),
    "api-load-spelling": (
        "crates/pack/src/v4.rs",
        "terms.push(std::str::from_utf8(&strings[a..b])?.to_owned());",
        "terms.push(std::str::from_utf8(&strings[a..b])?.to_lowercase());",
    ),
    "api-materialize-documents": (
        "crates/pack/src/v4.rs",
        "let asserted = bitmap::build(&flags);",
        "let asserted = bitmap::build(&flags);\n        let mut metadata = metadata;\n        metadata.documents.reverse();",
    ),
    "api-load-documents": (
        "crates/pack/src/v4.rs",
        "let metadata: Metadata = serde_json::from_slice(encoded_metadata)?;",
        "let mut metadata: Metadata = serde_json::from_slice(encoded_metadata)?;\n        metadata.documents.reverse();",
    ),
    "api-save-width": (
        "crates/pack/src/v4.rs",
        "term_offsets.push(dictionary_bytes as u64);",
        "term_offsets.push(term_offsets.last().unwrap() + term.chars().count() as u64);",
    ),
    "api-load-term-id": (
        "crates/pack/src/v4.rs",
        "self.terms.get(id as usize).map(String::as_str)",
        "self.terms.get((id ^ 1) as usize).map(String::as_str)",
    ),
    "api-load-provenance": (
        "crates/pack/src/v4.rs",
        "self.metadata.documents.len(),\n            &self.asserted,",
        "self.quads.len(),\n            &self.asserted,",
    ),
    "pull-named-advance": (
        "crates/reasoner/src/v4/delivery.rs",
        "return Some(named);\n                }",
        "return Some(named);\n                } else { let _ = source.next(); }",
    ),
    "pull-added-filter": (
        "crates/reasoner/src/v4/delivery.rs",
        "if overlay::matches(pattern, row.borrow()) {",
        "if !overlay::matches(pattern, row.borrow()) {",
    ),
    "pull-base-advance": (
        "crates/reasoner/src/v4/delivery.rs",
        "return Some(visible);\n                }",
        "return Some(visible);\n                } else { let _ = source.next(); }",
    ),
    "pull-prefetch": (
        "crates/reasoner/src/v4/delivery.rs",
        "if let Some(visible) = next_base(source, overlay) {",
        "let _ = extra.next(); if let Some(visible) = next_base(source, overlay) {",
    ),
    "pull-restart": (
        "crates/reasoner/src/v4/delivery.rs",
        "*packed = None;",
        "let _ = packed;",
    ),
    "pull-drop-tail": (
        "crates/reasoner/src/v4/delivery.rs",
        "    extra.next()",
        "    None",
    ),
    "api-dataset-select-columns": (
        "crates/reasoner/src/v4.rs",
        'slots.iter_mut().zip(["s", "p", "o"])',
        'slots.iter_mut().zip(["s", "o", "p"])',
    ),
    "api-dataset-select-direction": (
        "crates/reasoner/src/v4.rs",
        "visit([s, p, o])?;",
        "visit([o, p, s])?;",
    ),
    "api-dataset-select-failure": (
        "crates/reasoner/src/v4.rs",
        "visit([s, p, o])?;",
        "let _ = visit([s, p, o]);",
    ),
    "api-dataset-construct-direction": (
        "crates/reasoner/src/v4.rs",
        "visit([row.subject.into(), row.predicate.into(), row.object])?;",
        "visit([row.object, row.predicate.into(), row.subject.into()])?;",
    ),
    "api-dataset-construct-failure": (
        "crates/reasoner/src/v4.rs",
        "visit([row.subject.into(), row.predicate.into(), row.object])?;",
        "let _ = visit([row.subject.into(), row.predicate.into(), row.object]);",
    ),
    "api-dataset-blank-collapse": (
        "crates/reasoner/src/v4.rs",
        "visit([row.subject.into(), row.predicate.into(), row.object])?;",
        'let obj = match row.object { Term::BlankNode(_) => "_:single".parse::<Term>().unwrap(), t => t }; '
        'visit([row.subject.into(), row.predicate.into(), obj])?;',
    ),
    "api-dataset-blank-split": (
        "crates/reasoner/src/v4.rs",
        "visit([row.subject.into(), row.predicate.into(), row.object])?;",
        "let obj = match row.object { Term::BlankNode(_) => Term::BlankNode(oxrdf::BlankNode::default()), t => t }; "
        "visit([row.subject.into(), row.predicate.into(), obj])?;",
    ),
    "api-dataset-copy": (
        "crates/reasoner/src/v4.rs",
        "fn copy(term: &Term) -> Term {\n        term.clone()",
        'fn copy(_: &Term) -> Term {\n        "<urn:other>".parse().unwrap()',
    ),
    "overlay-build-object": (
        "crates/reasoner/src/v4/overlay.rs",
        "internalize(dictionary, at(row, 2)),",
        "internalize(dictionary, at(row, 0)),",
    ),
    "api-dataset-added": (
        "crates/reasoner/src/v4.rs",
        "Box::new(extra.map(default_quad))",
        "Box::new(extra.take(0).map(default_quad))",
    ),
    "api-dataset-default-output": (
        "crates/reasoner/src/v4.rs",
        "fn default_quad([subject, predicate, object]:",
        "fn default_quad([object, predicate, subject]:",
    ),
    "api-dataset-named-view": (
        "crates/reasoner/src/v4.rs",
        ".matching(s, p, o, graph, view)",
        ".matching(s, p, o, graph, View::Closure)",
    ),
    "api-dataset-named-unchecked": (
        "crates/reasoner/src/v4.rs",
        "rows.checked(|| scope.check()).filter_map(|row|",
        "rows.checked(move || { let _scope = scope; Ok::<_, std::io::Error>(()) }).filter_map(|row|",
    ),
    "api-dataset-named-keys": (
        "crates/reasoner/src/v4.rs",
        "fn named(&self, [s, p, o]:",
        "fn named(&self, [o, p, s]:",
    ),
    "api-dataset-named-graph": (
        "crates/reasoner/src/v4.rs",
        ".matching(s, p, o, graph, view)",
        ".matching(s, p, o, graph.map(|_| DEFAULT_GRAPH), view)",
    ),
    "api-dataset-overlay-keys": (
        "crates/reasoner/src/v4.rs",
        "let pattern = [subject.cloned(), predicate.cloned(), object.cloned()];",
        "let pattern = [subject.cloned(), predicate.cloned(), None];",
    ),
    "api-dataset-ignore-graph": (
        "crates/reasoner/src/v4.rs",
        ".matching(s, p, o, graph, view)",
        ".matching(s, p, o, None, view)",
    ),
    "api-dataset-named-output": (
        "crates/reasoner/src/v4.rs",
        ".map(|([subject, predicate, object], graph)|",
        ".map(|([object, predicate, subject], graph)|",
    ),
    "api-dataset-register-bit": (
        "crates/reasoner/src/v4.rs",
        "for (graph, has_asserted, has_inferred) in pack.named_graphs() {",
        "for (graph, has_inferred, has_asserted) in pack.named_graphs() {",
    ),
    "api-dataset-union-keys": (
        "crates/reasoner/src/v4.rs",
        ".union_triples(s, p, o, view)",
        ".union_triples(s, o, p, view)",
    ),
    "api-dataset-bindings": (
        "crates/reasoner/src/v4.rs",
        "query, view, bindings, added, |results| {\n            let mut output",
        "query, view, &[], added, |results| {\n            let mut output",
    ),
    "api-prepare-rules": (
        "src/engine.rs",
        "p.build(&[], profile, rules)",
        "p.build(&[], profile, &[])",
    ),
    "api-materialize-user": (
        "crates/compiler/src/v4_materialize.rs",
        "rules.extend(user_rules.iter().cloned());",
        "rules.extend(user_rules.iter().take(0).cloned());",
    ),
    "api-materialize-filter": (
        "crates/compiler/src/v4_materialize.rs",
        "&f.var,",
        '"?g",',
    ),
    "rule-constants-column": (
        "crates/compiler/src/v4_materialize/constants.rs",
        "while i < 4 {",
        "while i < 3 {",
    ),
    "api-materialize-head": (
        "crates/compiler/src/v4_materialize.rs",
        "std::iter::once(&rule.head).chain(&rule.body).map(tokens)",
        "rule.body.iter().map(tokens)",
    ),
    "api-materialize-body": (
        "crates/compiler/src/v4_materialize.rs",
        ".chain(&rule.body).map(tokens)",
        ".chain(rule.body.iter().take(1)).map(tokens)",
    ),
    "compact-key": (
        "crates/pack/src/v4/compile_rows.rs",
        "    row.quad\n}",
        "    [row.quad[1], row.quad[2], row.quad[3], row.quad[0]]\n}",
    ),
    "pack-assemble": (
        "crates/pack/src/v4.rs",
        "source_ids: facts.source_ids,\n            metadata,",
        "source_ids: Vec::new(),\n            metadata,",
    ),
    "pack-borrow": (
        "crates/pack/src/v4.rs",
        "source_ids: &self.source_ids,",
        "source_ids: &self.pos,",
    ),
    "api-save-columns": (
        "crates/pack/src/v4.rs",
        "source_ids: facts.source_ids,\n                metadata: &metadata,",
        "source_ids: &self.pos,\n                metadata: &metadata,",
    ),
    "ids-interval-end": (
        "crates/compiler/src/v4/source_ids.rs",
        "offsets[row + 1] as usize",
        "offsets[row] as usize",
    ),
    "ids-expand-order": (
        "crates/compiler/src/v4_materialize.rs",
        "=> next.before(word),",
        "=> word.before(next),",
    ),
    "ids-expand-index": (
        "crates/compiler/src/v4_materialize.rs",
        "mapping[old] = words.len() as u32;",
        "mapping[old] = 0;",
    ),
    "api-materialize-seed-head": (
        "crates/compiler/src/v4_materialize.rs",
        "for atom in std::iter::once(&rule.head).chain(&rule.body) {",
        "for atom in &rule.body {",
    ),
    "api-materialize-seed-variable": (
        "crates/compiler/src/v4_materialize.rs",
        "let Cell::Fixed(id) = atom[2] else {\n                return Cow::Borrowed(quads);",
        "let Cell::Fixed(id) = atom[2] else {\n                continue;",
    ),
    "api-materialize-source-position": (
        "crates/compiler/src/v4.rs",
        ".map(|(row, quad)| (quad, row as u32)),",
        ".map(|(row, quad)| (quad, (row / 2) as u32)),",
    ),
    "api-materialize-checked-rows": (
        "crates/pack/src/v4.rs",
        "status = validate(&statement);",
        "if statement.asserted { status = validate(&statement); }",
    ),
    "api-materialize-groups": (
        "crates/compiler/src/v4_materialize.rs",
        'source_ids.extend_from_slice(pack.sources(row).expect("validated Pack provenance"));',
        'source_ids.extend(pack.sources(row).expect("validated Pack provenance").iter().take(1));',
    ),
    "api-materialize-remap": (
        "crates/compiler/src/v4_materialize.rs",
        "mapping[old] = words.len() as u32;",
        "mapping[old] = old as u32;",
    ),
    "api-materialize-output": (
        "crates/compiler/src/v4_materialize.rs",
        "rows.extend(inferred.into_iter().map(|quad| Statement {",
        "rows.extend(inferred.into_iter().take(0).map(|quad| Statement {",
    ),
    "api-materialize-bitmap": (
        "crates/pack/src/v4.rs",
        "let asserted = bitmap::build(&flags);",
        "let asserted = bitmap::build(&flags.iter().rev().copied().collect::<Vec<_>>());",
    ),
    "api-materialize-range": (
        "crates/pack/src/v4.rs",
        "let end = *self.source_offsets.get(row + 1)? as usize;",
        "let end = *self.source_offsets.get(row)? as usize;",
    ),
    "api-materialize-origins": (
        "crates/compiler/src/v4.rs",
        "sources: ids[start..end].to_vec(),",
        "sources: ids[start..end].iter().copied().take(1).collect(),",
    ),
    "api-save-index": (
        "crates/pack/src/v4.rs",
        "pos: &self.pos,",
        "pos: &self.spo,",
    ),
    "api-load-validate": (
        "crates/pack/src/v4.rs",
        "pack.validate()?;\n        Ok((pack, encoded_metadata))",
        "Ok((pack, encoded_metadata))",
    ),
    "api-load-flag": (
        "src/engine.rs",
        "pack.metadata().fixpoint_reached\n    }",
        "true\n    }",
    ),
    "api-query-local": (
        "src/engine.rs",
        "let admitted = crate::query::parse_local_query(query)?;",
        "let admitted = spargebra::SparqlParser::new().parse_query(query)?;",
    ),
    "api-query-view": (
        "src/engine.rs",
        "self.reasoner.execute(&admitted, view)",
        "self.reasoner.execute(&admitted, View::Closure)",
    ),
    "api-query-bound-view": (
        "src/engine.rs",
        "self.query_with_overlay(query, view, parameters, rdf_bindings, values, &[])",
        "let view = match view { View::Inferred => View::Closure, other => other }; "
        "self.query_with_overlay(query, view, parameters, rdf_bindings, values, &[])",
    ),
    "api-query-bound-input": (
        "src/engine.rs",
        "self.query_with_overlay(query, view, parameters, rdf_bindings, values, &[])",
        "self.query_with_overlay(query, view, parameters, &BTreeMap::new(), values, &[])",
    ),
    "api-derived-standalone": (
        "src/engine.rs",
        "self.reasoner.execute(&parsed, view)",
        "self.reasoner.execute(&parsed, View::Closure)",
    ),
    "api-validate-inactive-custom-shape": (
        "src/shacl.rs",
        "if !self.without_custom_constraints.contains(shape) {",
        "if self.without_custom_constraints.is_empty() {",
    ),
    "api-validate-nullable-cache": (
        "src/shacl.rs",
        "if let Some(nullable) = self.nullable.get() {\n            return Ok(nullable);",
        "if let Some(nullable) = self.nullable.get() {\n            return Ok(!nullable);",
    ),
    "api-validate-nullable": (
        "src/shacl.rs",
        "Op::Star | Op::Optional => Ok(true)",
        "Op::Star | Op::Optional => Ok(false)",
    ),
    "api-validate-inverse": (
        "src/shacl.rs",
        "steps.reverse();",
        "steps.rotate_left(0);",
    ),
    "constraint-sibling-stop": (
        "src/shacl/constraints.rs",
        "match tally(siblings, false, check)",
        "match tally(siblings, true, check)",
    ),
    "api-validate-qualified-prefix": (
        "src/shacl.rs",
        "count += 1u64;",
        "count += 1u64; break;",
    ),
    "api-validate-qualified-limit": (
        "src/shacl.rs",
        'constraints::outside(local == "qualifiedMinCount", count, bound)',
        'constraints::outside(true, count, bound)',
    ),
    "api-validate-qualified-row": (
        "src/shacl.rs",
        '("qualifiedMaxCount", "QualifiedMaxCountConstraintComponent")',
        '("qualifiedMaxCount", "QualifiedMinCountConstraintComponent")',
    ),
    "api-validate-qualified-parents": (
        "src/shacl.rs",
        'for parent in self.shapes.subjects(&iri(&format!("{SH}property")), shape) {',
        'for parent in self.shapes.subjects(&iri(&format!("{SH}property")), shape).into_iter().take(1) {',
    ),
    "api-validate-qualified-order": (
        "src/shacl.rs",
        "let siblings: Vec<_> = siblings.into_iter().collect();",
        "let siblings: Vec<_> = siblings.into_iter().rev().collect();",
    ),
    "api-validate-sibling-child": (
        "src/shacl.rs",
        "constraints::qualifies(passed, &siblings,",
        "constraints::qualifies(!passed, &siblings,",
    ),
    "api-validate-sibling-scope": (
        "src/shacl.rs",
        "shapes.subjects(&property_link, &node)",
        "shapes.subjects(&qualified, &node)",
    ),
    "api-validate-sibling": (
        "src/shacl.rs",
        "siblings.remove(&child);",
        "",
    ),
    "api-validate-projection-class": (
        "src/shacl.rs",
        "| ComponentIR::NodeKind(_)",
        "| ComponentIR::NodeKind(_) | ComponentIR::Class(_)",
    ),
    "api-validate-projection-kind": (
        "src/shacl.rs",
        "| ComponentIR::NodeKind(_)",
        "",
    ),
    "api-validate-projection-embedded": (
        "src/shacl.rs",
        "&& matches!(self.data, ValidationData::Pack { .. })",
        "&& matches!(self.data, ValidationData::Pack { graph: crate::rdf_graph::GraphSource::Resident(_), .. })",
    ),
    "api-validate-projection-window": (
        "src/shacl.rs",
        "for (index, object) in values.iter().enumerate() {\n            if index % 256 == 0 {",
        "for (index, object) in values.iter().enumerate() {\n            if index % 512 == 0 {",
    ),
    "api-validate-projection-components": (
        "src/shacl.rs",
        "for component in shape.components() {\n        check()?;",
        "for component in shape.components() {",
    ),
    "api-validate-projection-finish": (
        "src/shacl.rs",
        "    check()?;\n    Ok(Some(graph))",
        "    Ok(Some(graph))",
    ),
    "api-validate-count-projection": (
        "src/shacl.rs",
        "add_native(&mut graph, focus, &predicate, &native_term(object)?)?;",
        "add_native(&mut graph, &predicate, focus, &native_term(object)?)?;",
    ),
    "api-validate-native-view": (
        "src/shacl.rs",
        "pack.union_triples(None, None, None, targets::data_view())",
        "pack.union_triples(None, None, None, ontokiln_pack::v4::View::Asserted)",
    ),
    "api-validate-native-columns": (
        "src/shacl.rs",
        "add_native(&mut graph, s, p, o)?;",
        "add_native(&mut graph, p, s, o)?;",
    ),
    "api-validate-native-cache": (
        "src/shacl.rs",
        "graph: crate::rdf_graph::GraphSource::Resident(_),",
        "graph: crate::rdf_graph::GraphSource::Ready(_),",
    ),
    "api-validate-native-embedded": (
        "src/shacl.rs",
        "graph: crate::rdf_graph::GraphSource::Embedded(_),",
        "graph: crate::rdf_graph::GraphSource::Ready(_),",
    ),
    "api-validate-native-pack-window": (
        "src/shacl.rs",
        "pack.checked_union_triples(None, None, None, targets::data_view(), &mut check)",
        "pack.checked_union_triples(None, None, None, targets::data_view(), || Ok::<(), std::io::Error>(()))",
    ),
    "api-validate-native-pack-finish": (
        "src/shacl.rs",
        "        check()?;\n    } else {\n        for ids in pack.union_triples",
        "    } else {\n        for ids in pack.union_triples",
    ),
    "api-validate-class-view": (
        "src/shacl.rs",
        "let view = targets::data_view();\n    let width",
        "let view = ontokiln_pack::v4::View::Asserted;\n    let width",
    ),
    "api-validate-class-subclass": (
        "src/shacl.rs",
        'pack.term_id("<http://www.w3.org/2000/01/rdf-schema#subClassOf>")',
        'pack.term_id("<http://www.w3.org/2000/01/rdf-schema#subPropertyOf>")',
    ),
    "api-validate-class-window": (
        "src/shacl.rs",
        "pack.checked_union_triples(Some(subject), Some(predicate), None, view, check)",
        "pack.checked_union_triples(Some(subject), Some(predicate), None, view, || Ok::<(), anyhow::Error>(()))",
    ),
    "api-validate-class-budget": (
        "src/shacl.rs",
        "remaining.checked_sub(width)",
        "remaining.checked_sub(width.saturating_sub(1))",
    ),
    "api-validate-eager": (
        "src/engine.rs",
        "shapes.unwrap_or_else(|| self.data_graph())",
        "shapes.unwrap_or(self.data_graph())",
    ),
    "api-validate-empty-dataset": (
        "src/rdf_graph.rs",
        "Some(self.source.get().query_dataset()?)",
        "Some(oxrdf::Dataset::new())",
    ),
    "api-validate-sparql-view": (
        "crates/reasoner/src/v4.rs",
        "view: View::Closure,\n        names: &[],",
        "view: View::Asserted,\n        names: &[],",
    ),
    "api-validate-sparql-unmetered": (
        "src/rdf_graph.rs",
        "ontokiln_reasoner::v4::controlled_closure_dataset(pack, scope)",
        "{ let _scope = scope; ontokiln_reasoner::v4::closure_dataset(pack) }",
    ),
    "api-validate-sparql-graphs": (
        "src/rdf_graph.rs",
        "            query.dataset_mut().set_available_named_graphs(Vec::new());\n",
        "",
    ),
    "api-validate-external": (
        "src/engine.rs",
        "self.validate(Some(&shapes), selected_shapes, focus_node, max_depth)",
        "self.validate(None, selected_shapes, focus_node, max_depth)",
    ),
    "api-dataset-names": (
        "crates/reasoner/src/v4.rs",
        "&self.named_inferred,",
        "&self.named_asserted,",
    ),
    "cost-public-slot": (
        "crates/reasoner/src/v4/controlled.rs",
        "variable.as_ref().zip(row.get(index))",
        "variable.as_ref().zip(row.get(index + 1))",
    ),
    "cost-class-width": (
        "src/shacl.rs",
        "charge_native(scope, NativeShaclStage::Graph, width)?;",
        "charge_native(scope, NativeShaclStage::Graph, width / 2)?;",
    ),
    "api-derived-output-slot": (
        "crates/reasoner/src/v4.rs",
        "var.as_ref().zip(row.get(index))",
        "var.as_ref().zip(row.get(index + 1))",
    ),
    "api-derived-overlay": (
        "src/engine.rs",
        "self.query_with_overlay(query, view, parameters, rdf_bindings, values, &overlay)",
        "self.query_with_overlay(query, view, parameters, rdf_bindings, values, &[])",
    ),
    "api-derived-budget": (
        "src/engine.rs",
        "visited <= max_intermediate_rows,",
        "visited < max_intermediate_rows,",
    ),
    "api-derived-carry": (
        "src/engine.rs",
        "visited = count;",
        "visited = count - 1;",
    ),
    "api-derived-full-set": (
        "src/engine.rs",
        "self.contains(fact)",
        "!self.contains(fact)",
    ),
    "api-derived-error": (
        "src/engine.rs",
        "BUDGET_EXHAUSTED|derived query fact limit",
        "BUDGET_EXHAUSTED|derived query intermediate row limit",
    ),
    "api-derived-count": (
        "src/engine.rs",
        "derived_queries.len() <= 32",
        "derived_queries.len() < 32",
    ),
    "api-derived-visible": (
        "src/engine/isolation.rs",
        "self(query, visible)",
        "self(query, &[])",
    ),
    "api-derived-late-prefix": (
        "src/engine/isolation.rs",
        "self(query, visible)",
        "self(query, &visible[..visible.len().min(16)])",
    ),
    "api-derived-extend": (
        "src/engine/isolation.rs",
        "overlay.extend(rows);",
        "*overlay = rows;",
    ),
    "charge-increment": (
        "src/engine.rs",
        "visited.checked_add(1)",
        "visited.checked_add(0)",
    ),
    "charge-fact-limit": (
        "src/engine.rs",
        "seen.size() < max_derived_facts",
        "seen.size() <= max_derived_facts",
    ),
    "charge-duplicate": (
        "src/engine.rs",
        "if seen.known(fact)",
        "if !seen.known(fact)",
    ),
    "charge-priority": (
        "src/engine.rs",
        "(false, _) => DerivedCharge::Rows",
        "(false, _) => DerivedCharge::Facts",
    ),
    "api-validate-focus": (
        "src/shacl.rs",
        "targets::choose(&graph, shape, focus.as_ref())?",
        "targets::choose(&graph, shape, None)?",
    ),
    "api-validate-view": (
        "src/engine.rs",
        "crate::shacl::targets::data_view()",
        "View::Asserted",
    ),
    "api-validate-count": (
        "src/engine.rs",
        "\"violations\":report.count,",
        "\"violations\":report.checked,",
    ),
    "walk-scope-input": (
        "crates/compiler/src/v4.rs",
        "let object = scope_object(quad.object, &mut scope);",
        "let object = quad.object;",
    ),
    "walk-scope-shapes": (
        "src/engine.rs",
        "ontokiln_compiler::v4::scope_object(quad.object, &mut scope).to_string()",
        "quad.object.to_string()",
    ),
    "walk-scope-subject": (
        "crates/compiler/src/v4.rs",
        "if let NamedOrBlankNode::BlankNode(blank) = &mut triple.subject {\n            *blank = scope(blank.clone());\n        }",
        "",
    ),
    "walk-scope-leaf": (
        "crates/compiler/src/v4.rs",
        "if let Term::BlankNode(blank) = cursor {\n        *blank = scope(blank.clone());\n    }",
        "",
    ),
    "walk-entry": (
        "crates/reasoner/src/parameters.rs",
        "slots.walk(&mut query)?;",
        "",
    ),
    "walk-template": (
        "crates/reasoner/src/parameters.rs",
        "self.cells(&mut slot)?;",
        "",
    ),
    "query-derived-projection": (
        "src/query/request.rs",
        'columns.has("o")',
        'columns.has("s")',
    ),
    "walk-branch": (
        "crates/reasoner/src/parameters.rs",
        "self.expr(t)?;\n                self.expr(f)?",
        "self.expr(t)?;\n                self.expr(t)?",
    ),
    "walk-subject": (
        "crates/reasoner/src/parameters.rs",
        "self.term(subject, true)?;",
        "self.term(subject, false)?;",
    ),
    "query-expose": (
        "src/query/request.rs",
        "request.has_bindings() && A::select(&query)",
        "request.has_bindings() && !A::select(&query)",
    ),
    "path-lookup": (
        "src/shacl/path.rs",
        'graph.first(key, "inversePath")',
        'graph.first(key, "alternativePath")',
    ),
    "eval-scope": (
        "src/shacl/evaluation.rs",
        'bindings.set("currentShape", shape)',
        'bindings.set("currentShape", focus)',
    ),
    "eval-core": (
        "src/shacl/evaluation.rs",
        "closed || components || properties",
        "closed || components && properties",
    ),
    "eval-custom": (
        "src/shacl/evaluation.rs",
        "api.report(component, node)",
        "api.report(node, component)",
    ),
    "eval-solution-row": (
        "src/shacl/evaluation.rs",
        "api.render(&rows[i])",
        "api.render(&rows[0])",
    ),
    "eval-solution-failure": (
        "src/shacl/evaluation.rs",
        "if A::failed(&rows[i]) {",
        "if A::failed(&rows[0]) {",
    ),
    "eval-direct": (
        "src/shacl/evaluation.rs",
        "api.select(text, focus)",
        "api.select(focus, text)",
    ),
    "eval-product": (
        "src/shacl/evaluation.rs",
        "row.with_term(name, &terms[j])",
        "row.with_term(name, &terms[0])",
    ),
    "query-columns": (
        "src/query/request.rs",
        "rows[i].restrict(keep)?;",
        "rows[0].restrict(keep)?;",
    ),
    "path-sequence": (
        "src/shacl/path.rs",
        'G::join("(", "/", ")", children)',
        'G::join("(", "|", ")", children)',
    ),
    "path-depth": (
        "src/shacl/path.rs",
        '&keys[i], fuel - 1',
        '&keys[i], fuel',
    ),
    "path-order": (
        "src/shacl/path.rs",
        '&keys[i], fuel - 1',
        '&keys[0], fuel - 1',
    ),
    "constraint-bound": (
        "src/shacl/constraints.rs",
        'count < bound',
        'count <= bound',
    ),
    "constraint-xone": (
        "src/shacl/constraints.rs",
        'Logical::ExactlyOne => passed != 1',
        'Logical::ExactlyOne => passed == 0',
    ),
    "constraint-query": (
        "src/shacl/constraints.rs",
        '(1, 0) => Some(Form::Ask)',
        '(1, 0) => Some(Form::Select)',
    ),
    "constraint-ask": (
        "src/shacl/constraints.rs",
        'Some(!value)',
        'Some(value)',
    ),
    "constraint-select": (
        "src/shacl/constraints.rs",
        'Some(rows > 0)',
        'Some(rows == 0)',
    ),
    "constraint-stop": (
        "src/shacl/constraints.rs",
        'if first {',
        'if !first {',
    ),
    "constraint-count": (
        "src/shacl/constraints.rs",
        'passed += 1;',
        'passed += 2;',
    ),
    "compiler": (
        "crates/compiler/src/v4/term_remap.rs",
        "mapped(quad[0], dictionary, sentinel)",
        "mapped(quad[1], dictionary, sentinel)",
    ),
    "section-end": (
        "crates/pack/src/v4/wire_layout.rs",
        "width > body - start",
        "width >= body - start",
    ),
    "wire": (
        "crates/pack/src/v4/wire_layout.rs",
        "quads * 12",
        "quads * 8",
    ),
    "overlay-skip": (
        "crates/reasoner/src/v4/overlay.rs",
        "let mut i = 0;",
        "let mut i = 1;",
    ),
    "overlay-decode": (
        "crates/reasoner/src/v4/overlay.rs",
        "Encoded::Stored(id) => dictionary.read(id),",
        "Encoded::Stored(_) => dictionary.read(0),",
    ),
    "overlay-external-identity": (
        "crates/reasoner/src/v4/overlay.rs",
        "T::same(value, found),",
        "T::same(value, value),",
    ),
    "dataset-overlay-only": (
        "crates/reasoner/src/v4/delivery.rs",
        "Route::OverlayOnly => Scan::Added,",
        "Route::OverlayOnly => Scan::Empty,",
    ),
    "overlay-match": (
        "crates/reasoner/src/v4/overlay.rs",
        "agrees(at(pattern, 2), at(row, 2))",
        "agrees(at(pattern, 2), at(row, 1))",
    ),
    "overlay-overlap": (
        "crates/reasoner/src/v4/overlay.rs",
        "if added.contains_row(&triple) {",
        "if !added.contains_row(&triple) {",
    ),
    "dataset-bound-foreign": (
        "crates/reasoner/src/v4/delivery.rs",
        "Some(Encoded::External(_)) => None,",
        "Some(Encoded::External(_)) => Some(None),",
    ),
    "dataset-bound-stored": (
        "crates/reasoner/src/v4/delivery.rs",
        "Some(Encoded::Stored(id)) => Some(Some(*id)),",
        "Some(Encoded::Stored(_)) => Some(None),",
    ),
    "dataset-catalog": (
        "crates/reasoner/src/v4/delivery.rs",
        "if graph != default {",
        "if graph == default {",
    ),
    "dataset-view": (
        "crates/reasoner/src/v4/delivery.rs",
        "View::Inferred => inferred,",
        "View::Inferred => asserted,",
    ),
    "dataset-graph": (
        "crates/reasoner/src/v4/delivery.rs",
        "Route::OneNamed(id) => Scan::Named([s, p, o], Some(id)),",
        "Route::OneNamed(_) => Scan::Named([s, p, o], None),",
    ),
    "dataset-project": (
        "crates/reasoner/src/v4/delivery.rs",
        "Encoded::Stored(row[3]),",
        "Encoded::Stored(row[1]),",
    ),
    "dataset-dispatch": (
        "crates/reasoner/src/v4/delivery.rs",
        "Scan::Named(keys, graph) => dataset.named(keys, graph, view),",
        "Scan::Named(keys, _) => dataset.named(keys, None, view),",
    ),
    "dataset": (
        "crates/reasoner/src/v4/dataset_route.rs",
        "Scope::AllNamed if pack_terms => Route::AllNamed,",
        "Scope::AllNamed if pack_terms => Route::DefaultUnion,",
    ),
    "report-visit": (
        "src/shacl/report.rs",
        "let mut j = 0;",
        "let mut j = 1;",
    ),
    "report-count": (
        "src/shacl/report.rs",
        "targets += group.nodes.len();",
        "targets += 1;",
    ),
    "report-late-error": (
        "src/shacl/report.rs",
        "context.check()?;",
        "let _ = context.check();",
    ),
    "report-before-sort": (
        "src/shacl/report.rs",
        '    if let Err(error) = checkpoint.poll() {\n        return Err(error);\n    }\n    R::sort(&mut violations);',
        "    R::sort(&mut violations);",
    ),
    "report-after-sort": (
        "src/shacl/report.rs",
        '    R::sort(&mut violations);\n    if let Err(error) = checkpoint.poll() {\n        return Err(error);\n    }',
        "    R::sort(&mut violations);",
    ),
    "report-duplicates": (
        "src/shacl/report.rs",
        "R::dedup(&mut violations);",
        "R::sort(&mut violations);",
    ),
    "report-conforms": (
        "src/shacl/report.rs",
        "conforms: violations.is_empty(),",
        "conforms: !violations.is_empty(),",
    ),
    "report-status": (
        "src/shacl/report.rs",
        "count: violations.len(),",
        "count: groups.len(),",
    ),
    "publication-unmarked": (
        "src/engine/publication.rs",
        "if O::marked(&pack) {",
        "if !O::marked(&pack) {",
    ),
    "publication-build": (
        "src/engine/publication.rs",
        "Ok(engine) => Ok((engine, stats)),",
        "Ok(_engine) => Err(O::incomplete()),",
    ),
    "isolation-cache-key": (
        "src/engine/isolation.rs",
        "M::same(previous, &config)",
        "M::same(previous, previous)",
    ),
    "isolation-cache-clear": (
        "src/engine/isolation.rs",
        "cache.entries = M::empty();",
        "let _ = M::empty();",
    ),
    "isolation-cache-insert": (
        "src/engine/isolation.rs",
        "cache.entries.store(shape, &schema);",
        "let _ = &schema;",
    ),
    "isolation-query-order": (
        "src/engine/isolation.rs",
        "let mut i = 0;",
        "let mut i = 1;",
    ),
    "isolation-query-visibility": (
        "src/engine/isolation.rs",
        "pass.run(&queries[i], &overlay)",
        "pass.run(&queries[i], &[])",
    ),
    "isolation-query-replace": (
        "src/engine/isolation.rs",
        "Ok(rows) => F::extend(&mut overlay, rows),",
        "Ok(rows) => overlay = rows,",
    ),
    "isolation-query-partial": (
        "src/engine/isolation.rs",
        "Err(error) => return Err(error),",
        "Err(error) => return if i == 0 { Err(error) } else { Ok(overlay) },",
    ),
    "isolation-visit-count": (
        "src/engine/isolation.rs",
        "A::empty(), 0)",
        "A::empty(), 1)",
    ),
    "targets-discovery": (
        "src/shacl/targets.rs",
        'graph.subjects_of("targetNode")',
        'graph.subjects_of("targetClass")',
    ),
    "targets-untyped": (
        "src/shacl/targets.rs",
        "&& !graph.targeted(shape)",
        "&& graph.targeted(shape)",
    ),
    "targets-view": (
        "src/shacl/targets.rs",
        "View::Closure",
        "View::Asserted",
    ),
    "targets-shape": (
        "src/shacl/targets.rs",
        "!graph.node_shape(shape) && !graph.property_shape(shape)",
        "!graph.node_shape(shape) || !graph.property_shape(shape)",
    ),
    "targets-focus": (
        "src/shacl/targets.rs",
        "Ok(G::single(node))",
        "Ok(G::single(shape))",
    ),
    "targets-class": (
        "src/shacl/targets.rs",
        "if graph.is_class(shape)",
        "if !graph.is_class(shape)",
    ),
    "targets-objects": (
        "src/shacl/targets.rs",
        "Kind::Objects => graph.objects(key)",
        "Kind::Objects => graph.subjects(key)",
    ),
    "targets-custom": (
        "src/shacl/targets.rs",
        "expand(graph, shape, nodes, Kind::Custom)",
        "expand(graph, shape, nodes, Kind::Class)",
    ),
    "shacl": (
        "src/shacl/budget.rs",
        "depth > max_depth",
        "depth >= max_depth",
    ),
    "midpoint": (
        "crates/pack/src/v4/matching_kernel.rs",
        "size -= half;",
        "size -= half - 1;",
    ),
    "iterator": (
        "crates/pack/src/v4/matching_kernel.rs",
        "self.cursor += 1;",
        "self.cursor += 2;",
    ),
    "adapter": (
        "crates/pack/src/v4/matching.rs",
        "&self.pos,\n            &self.osp,",
        "&self.osp,\n            &self.pos,",
    ),
    "index-reject-valid": (
        "crates/pack/src/v4/matching_kernel.rs",
        "if index.len() != quads.len() {",
        "if index.len() <= quads.len() {",
    ),
    "index": (
        "crates/pack/src/v4/matching_kernel.rs",
        "before(previous, current, false)",
        "before(previous, current, true)",
    ),
    "union-omit-object": (
        "crates/pack/src/v4/matching_kernel.rs",
        " && previous[2] == current[2]",
        "",
    ),
    "union": (
        "crates/pack/src/v4/matching_kernel.rs",
        "if !same_triple(self.previous, triple) {",
        "if same_triple(self.previous, triple) {",
    ),
    "rebuild-metadata": (
        "src/delivery.rs",
        "a.metadata() == b.metadata() && ",
        "",
    ),
    "rebuild-dictionary": (
        "src/delivery.rs",
        "a.terms() == b.terms() && ",
        "",
    ),
    "rebuild-count": (
        "src/delivery.rs",
        " && a.quad_count() == b.quad_count()",
        "",
    ),
    "rebuild-quad": (
        "src/delivery.rs",
        "a.quad(i) == b.quad(i)\n                && ",
        "",
    ),
    "rebuild-bit": (
        "src/delivery.rs",
        " && a.is_asserted(i) == b.is_asserted(i)",
        "",
    ),
    "rebuild-sources": (
        "src/delivery.rs",
        " && a.sources(i) == b.sources(i)",
        "",
    ),
    "rebuild-tail": (
        "src/delivery.rs",
        "for i in 0..a.quad_count() {",
        "for i in 0..a.quad_count().saturating_sub(1) {",
    ),
    "rebuild-ignore-error": (
        "src/main.rs",
        "delivery::verify_rebuild(&engine, &sources, &profile, &rules)?;",
        "let _ = delivery::verify_rebuild(&engine, &sources, &profile, &rules);",
    ),
    "decision-01": (
        "crates/compiler/src/v4_materialize.rs",
        "\"datalog-v1\",\n            \"rdfs-supported-v1\",",
        "\"other-v1\",\n            \"rdfs-supported-v1\",",
    ),
    "decision-02": (
        "crates/compiler/src/v4.rs",
        "!source.document_id.is_empty() && seen.insert(source.document_id.as_str())",
        "!source.document_id.is_empty() || seen.insert(source.document_id.as_str())",
    ),
    "decision-03": (
        "crates/compiler/src/v4_projection.rs",
        "&& rule.types.as_ref().is_none_or",
        "|| rule.types.as_ref().is_none_or",
    ),
    "decision-04": (
        "src/identity.rs",
        "Sha256::digest(bytes)",
        "Sha256::digest(&bytes[1..])",
    ),
    "decision-05": (
        "src/artifact.rs",
        "manifest.pack.bytes > 0",
        "manifest.pack.bytes != 1",
    ),
    "decision-06": (
        "src/query.rs",
        "self.word.eq_ignore_ascii_case(\"FROM\") || self.word.eq_ignore_ascii_case(\"SERVICE\")",
        "self.word.eq_ignore_ascii_case(\"FROM\") && self.word.eq_ignore_ascii_case(\"SERVICE\")",
    ),
    "decision-07": (
        "crates/reasoner/src/parameters.rs",
        ".eq(names.iter().copied())",
        ".ne(names.iter().copied())",
    ),
    "decision-08": (
        "src/engine.rs",
        "reserved != Some(&fact[1])",
        "reserved != Some(&fact[0])",
    ),
    "decision-09": (
        "src/shacl.rs",
        "t[1] == disjoint && value(&t[2]) == \"true\"",
        "t[1] == disjoint && value(&t[2]) == \"false\"",
    ),
    "decision-09report": (
        "src/shacl.rs",
        "let violations = Value::Array(result.violations);",
        "let violations = Value::Array(coverage.clone());",
    ),
    "decision-09cache-key": (
        "src/shacl.rs",
        "self.cache.get(shape)?.cache.get(focus)",
        "self.cache.get(focus)?.cache.get(shape)",
    ),
    "decision-09cache-report": (
        "src/shacl.rs",
        "return Ok(rows.clone());",
        "return Ok(Vec::new());",
    ),
    "decision-09cache": (
        "src/shacl.rs",
        "return Ok(rows.is_empty());",
        "return Ok(!rows.is_empty());",
    ),
    "decision-09sort": (
        "src/shacl.rs",
        "left_key.cmp(&right_key)",
        "right_key.cmp(&left_key)",
    ),
    "decision-09focus": (
        "src/shacl.rs",
        "if !have_focus_order {",
        "if have_focus_order {",
    ),
    "cost-shacl-list-room": (
        "src/shacl.rs",
        "    items < 256\n",
        "    items <= 256\n",
    ),
    "cost-shacl-wire-size": (
        "src/shacl/wire.rs",
        "text.len().saturating_mul(6).saturating_add(2)",
        "text.len().saturating_mul(5).saturating_add(2)",
    ),
    "cost-shacl-wire-order": (
        "src/shacl/wire.rs",
        "if !encoded.starts_with(scratch) && !scratch.starts_with(encoded) {",
        "if !encoded.starts_with(scratch) || !scratch.starts_with(encoded) {",
    ),
    "decision-10focus": (
        "src/engine/provenance.rs",
        "row[\"subject_term\"]\n            .as_str()\n            .or_else(|| row[\"focus_term\"].as_str())",
        "row[\"focus_term\"].as_str()",
    ),
    "decision-10tag": (
        "src/engine/provenance.rs",
        "let key = format!(\"shapes:{index}\");",
        "let key = format!(\"pack:{index}\");",
    ),
    "decision-10": (
        "src/engine/provenance.rs",
        "pack.matching(Some(s), Some(p), Some(o), None, View::Closure)",
        "pack.matching(Some(s), Some(p), None, None, View::Closure)",
    ),
    "decision-11": (
        "crates/reasoner/src/v4/controlled.rs",
        "limit.is_some_and(|max| n >= max)",
        "limit.is_some_and(|max| n > max)",
    ),
    "decision-12": (
        "crates/compiler/src/v4_materialize/witness.rs",
        "used[..used.len() - 1].contains(&false)",
        "used[..0].contains(&false)",
    ),
    "decision-13": (
        "src/scenario.rs",
        "if seen == bags.len()",
        "if seen <= bags.len()",
    ),
    "decision-14": (
        "crates/compiler/src/v4/reuse.rs",
        "&& d.base_iri == s.base_iri",
        "|| d.base_iri == s.base_iri",
    ),
    "decision-16": (
        "src/diff.rs",
        "[(a, -1), (b, 1)]",
        "[(a, 1), (b, -1)]",
    ),
    "decision-01list": (
        "crates/compiler/src/v4_materialize.rs",
        "values.len() == 1",
        "values.len() != 1",
    ),
    "decision-03pair": (
        "crates/compiler/src/v4_projection.rs",
        "if !selected && !all_members.contains(subject)",
        "if selected && !all_members.contains(subject)",
    ),
    "decision-11stop": (
        "crates/reasoner/src/v4/controlled.rs",
        "if self.stop.get().is_none()",
        "if !self.stop.get().is_none()",
    ),
    "decision-12fp": (
        "crates/compiler/src/v4_materialize/witness.rs",
        "!original && fingerprint != meta.semantic_fingerprint",
        "!original && fingerprint == meta.semantic_fingerprint",
    ),
    "decision-13axis": (
        "src/scenario.rs",
        "!values.is_empty() && unique.len() == values.len()",
        "!values.is_empty() && unique.len() != values.len()",
    ),
    "decision-16side": (
        "src/diff.rs",
        "&mut delta.removed\n        } else {\n            &mut delta.added",
        "&mut delta.added\n        } else {\n            &mut delta.removed",
    ),
    "decision-16flip": (
        "src/diff.rs",
        "if old != new {",
        "if old == new {",
    ),
    "cost-cut": (
        "crates/pack/src/v4/matching_kernel.rs",
        "let half = size / 2;",
        "let half = size / 2 / 2 + 1;",
    ),
    "cost-page": (
        "vendor/spareval/src/rows.rs",
        "const PAGE: usize = 512;",
        "const PAGE: usize = 1024;",
    ),
    "cost-wire": (
        "crates/pack/src/v4/wire_layout.rs",
        "+ sources * 4",
        "+ sources * 8",
    ),
    "cost-runtime-ceiling": (
        "crates/reasoner/src/v4/controlled.rs",
        "(next <= limit.unwrap_or(usize::MAX)).then_some(next)",
        "(next < limit.unwrap_or(usize::MAX)).then_some(next)",
    ),
    "cost-meter": (
        "crates/reasoner/src/v4/controlled.rs",
        "limit.is_some_and(|max| n >= max)",
        "limit.is_some_and(|max| n >= max / 2)",
    ),
    "cost-seedcopy": (
        "crates/compiler/src/v4_materialize.rs",
        "if count > quads.len() / 2 {",
        "if count > quads.len() {",
    ),
    "cost-trim": (
        "crates/compiler/src/v4.rs",
        "left == count / 2 || left == count / 4",
        "left == count / 3 || left == count / 4",
    ),
    "cost-domain": (
        "crates/pack/src/v4/stream.rs",
        "    !manifest\n}",
        "    manifest\n}",
    ),
    "cost-bind": (
        "crates/pack/src/v4/stream.rs",
        "(manifest && file_ok) || (!manifest && body_ok)",
        "(manifest || file_ok) || (!manifest && body_ok)",
    ),
    "cost-window": (
        "crates/pack/src/v4/stream.rs",
        "const WINDOW: usize = 65536;",
        "const WINDOW: usize = 131072;",
    ),
    "cost-accept": (
        "crates/pack/src/v4/stream.rs",
        "same_counts && same_body && exact_end",
        "same_counts && !same_body && exact_end",
    ),
    "cost-column": (
        "crates/pack/src/v4/stream.rs",
        "while self.failure.is_none() {",
        "while true {",
    ),
    "cost-normalizebudget": (
        "crates/compiler/src/v4.rs",
        "const NORMALIZE_CHECK_ROWS: usize = 256;",
        "const NORMALIZE_CHECK_ROWS: usize = 257;",
    ),
    "cost-compactbudget": (
        "crates/pack/src/v4.rs",
        "const COMPACT_CHECK_ROWS: usize = 256;",
        "const COMPACT_CHECK_ROWS: usize = 257;",
    ),
    "cost-wordreservation": (
        "crates/compiler/src/v4.rs",
        "if document_count == 1 {",
        "if document_count == 2 {",
    ),
    "cost-sortwindow": (
        "crates/compiler/src/v4.rs",
        "const SOURCE_SORT_ROWS: usize = 8192;",
        "const SOURCE_SORT_ROWS: usize = 8193;",
    ),
    "cost-scanwindow": (
        "crates/compiler/src/v4_materialize/saturation_control.rs",
        "const SCAN_WINDOW: usize = 256;",
        "const SCAN_WINDOW: usize = 257;",
    ),
    "cost-iriframe": (
        "crates/compiler/src/v4.rs",
        "iri.push('>');",
        "iri.push(']');",
    ),
    "cost-rawquote": (
        "crates/compiler/src/v4.rs",
        "byte != b'\"' && byte != b'\\\\'",
        "byte != b'#' && byte != b'\\\\'",
    ),
    "cost-localtermcount": (
        "crates/compiler/src/v4.rs",
        "self.named.len() + self.other.len()",
        "self.named.len() + self.named.len()",
    ),
    "cost-wordwindow": (
        "crates/compiler/src/v4/word_order.rs",
        "const WORD_SORT_WINDOW: usize = 4096;",
        "const WORD_SORT_WINDOW: usize = 4097;",
    ),
    "cost-wordoutput": (
        "crates/compiler/src/v4/word_order.rs",
        "        output += 1;",
        "        output += 2;",
    ),
    "cost-frontierwindow": (
        "crates/compiler/src/v4_materialize/frontier.rs",
        "const FRONTIER_WINDOW: usize = 4096;",
        "const FRONTIER_WINDOW: usize = 4097;",
    ),
    "cost-frontierreserve": (
        "crates/compiler/src/v4_materialize/frontier.rs",
        "if additional > FRONTIER_WINDOW {",
        "if additional >= FRONTIER_WINDOW {",
    ),
    "cost-frontierrow": (
        "crates/compiler/src/v4_materialize/frontier.rs",
        "\n        let position = rows.len();",
        "\n        let position = rows.len() + 1;",
    ),
    "cost-frontierrehash": (
        "crates/compiler/src/v4_materialize/frontier.rs",
        "if required <= self.table.capacity() {",
        "if required < self.table.capacity() {",
    ),
    "cost-frontiersuffix": (
        "crates/compiler/src/v4_materialize/candidates.rs",
        "index.partition_point(|&row| row < first)",
        "index.partition_point(|&row| row <= first)",
    ),
    "cost-validationwindow": (
        "crates/pack/src/v4.rs",
        "const VALIDATION_CHECK_ROWS: usize = 256;",
        "const VALIDATION_CHECK_ROWS: usize = 257;",
    ),
    "cost-dictionaryblank": (
        "crates/pack/src/v4.rs",
        "oxrdf::Term::BlankNode(_) => Self::Blank,",
        "oxrdf::Term::BlankNode(_) => Self::Other,",
    ),
    "cost-prepare": (
        "crates/compiler/src/v4.rs",
        "const PARSE_CHECK_ROWS: usize = 256;",
        "const PARSE_CHECK_ROWS: usize = 257;",
    ),
    "cost-savebytes": (
        "src/engine/controlled.rs",
        "options.max_output_bytes.is_some_and(|limit| bytes > limit)",
        "options.max_output_bytes.is_some_and(|limit| bytes >= limit)",
    ),
    "cost-guard": (
        "crates/compiler/src/v4_materialize/join.rs",
        "delta.predicate_count(p) > 0",
        "delta.predicate_count(p) > 1",
    ),
    "cost-variable": (
        "crates/compiler/src/v4_materialize/join.rs",
        "Cell::Var(_) => true,",
        "Cell::Var(_) => false,",
    ),
    "index-prior": (
        "crates/compiler/src/v4_materialize/index_plan.rs",
        "while i < end {",
        "while i + 1 < end {",
    ),
    "index-po": (
        "crates/compiler/src/v4_materialize/index_plan.rs",
        "Key::PredicateObject(_, _) => self.po = true,",
        "Key::PredicateObject(_, _) => self.po = false,",
    ),
    "index-partial": (
        "crates/compiler/src/v4_materialize/index_plan.rs",
        "Key::Subject(_) if !self.subject => Key::All,",
        "Key::Subject(_) if self.subject => Key::All,",
    ),
    "index-extra": (
        "crates/compiler/src/v4_materialize/relation.rs",
        "if plan.sp {",
        "if plan.sp || plan.po {",
    ),
    "cost-both": (
        "crates/compiler/src/v4_materialize/governed/predicate.rs",
        "a && b",
        "a || b",
    ),
    "cost-either": (
        "crates/compiler/src/v4_materialize/governed/predicate.rs",
        "a || b",
        "a && b",
    ),
    "cost-ops": (
        "crates/compiler/src/v4_materialize/governed/predicate.rs",
        "nodes * bindings",
        "nodes + bindings",
    ),
    "cost-blocksize": (
        "crates/compiler/src/v4_materialize/governed/blocks.rs",
        "4 * (columns + 2) * roots",
        "4 * (columns + 1) * roots",
    ),
    "cost-stable": (
        "crates/compiler/src/v4_materialize/governed/blocks.rs",
        "stable && bytes < flat",
        "stable || bytes < flat",
    ),
    "cost-copies": (
        "crates/compiler/src/v4_materialize/governed/blocks.rs",
        "after - before",
        "after + before",
    ),
    "cost-decode": (
        "crates/compiler/src/v4_materialize/governed/blocks.rs",
        "lo + hi * 4_294_967_296",
        "lo + 1 + hi * 4_294_967_296",
    ),
    "cost-attempt": (
        "crates/compiler/src/v4_materialize/governed/plan.rs",
        "grouped && maximum <= available && work > 0",
        "grouped && maximum < available && work > 0",
    ),
    "cost-rulebytes": (
        "crates/compiler/src/v4_materialize/governed/plan.rs",
        "scratch <= whole_word_bytes(available)",
        "scratch < whole_word_bytes(available)",
    ),
    "cost-reclaim": (
        "crates/compiler/src/v4_materialize/governed/budget.rs",
        "fallback < primary && need <= held",
        "fallback > primary && need <= held",
    ),
    "cost-water": (
        "crates/compiler/src/v4_materialize/governed/budget.rs",
        "current > prior",
        "current < prior",
    ),
    "cost-batch": (
        "crates/compiler/src/v4_materialize/governed/plan.rs",
        "lookups * (2 * depth) + visits",
        "lookups * depth + visits",
    ),
    "cost-penalty": (
        "crates/compiler/src/v4_materialize/governed/hybrid.rs",
        "fresh - old",
        "fresh + old",
    ),
    "cost-freed": (
        "crates/compiler/src/v4_materialize/governed/hybrid.rs",
        "total - 24 * rows",
        "total - 20 * rows",
    ),
    "cost-outputedge": (
        "crates/reasoner/src/v4/controlled.rs",
        "if data.len() > limit - self.bytes.len() {",
        "if data.len() >= limit - self.bytes.len() {",
    ),
    "cost-unionwindow": (
        "crates/pack/src/v4/matching_kernel.rs",
        "const UNION_WINDOW: usize = 256;",
        "const UNION_WINDOW: usize = 1024;",
    ),
    "cost-position": (
        "crates/compiler/src/v4_materialize/governed/sample.rs",
        "(2 * i + 1) * width / 64",
        "(2 * i) * width / 64",
    ),
    "cost-scale": (
        "crates/compiler/src/v4_materialize/governed/sample.rs",
        "(incoming * total + 31) / 32",
        "(incoming * total + 30) / 32",
    ),
    "cost-mean": (
        "crates/compiler/src/v4_materialize/governed/sample.rs",
        "(sum + 31) / 32",
        "(sum + 30) / 32",
    ),
    "cost-singleton": (
        "crates/compiler/src/v4_materialize/governed/sample.rs",
        "physical == 1",
        "physical <= 1",
    ),
    "cost-prefix-limit": (
        "crates/compiler/src/v4_materialize/governed/sample.rs",
        "width > 0 && width <= 512",
        "width > 0 && width <= 128",
    ),
    "cost-prefix-strata": (
        "crates/compiler/src/v4_materialize/governed/sample.rs",
        "correlated && width <= 128",
        "correlated && width <= 512",
    ),
    "cost-prefix-hash": (
        "crates/compiler/src/v4_materialize/governed/plan.rs",
        "s.probes < order[0].physical_width",
        "s.probes <= order[0].physical_width",
    ),
    "cost-overlap-budget": (
        "crates/compiler/src/v4_materialize/governed/sample.rs",
        "left <= 4096 && right <= 4096 - left",
        "left <= 4096 && right < 4096 - left",
    ),
    "cost-overlap-equal": (
        "crates/compiler/src/v4_materialize/governed/sample.rs",
        "(left <= right, right <= left)",
        "(left < right, right <= left)",
    ),
    "cost-hash-entry": (
        "crates/compiler/src/v4_materialize/governed/sample.rs",
        "count + 1",
        "count + 2",
    ),
    "cost-hash-probe-quote": (
        "crates/compiler/src/v4_materialize/governed/plan.rs",
        "parents + visits",
        "visits",
    ),
    "cost-raise": (
        "crates/compiler/src/v4_materialize/governed/sample.rs",
        "observed > uniform",
        "observed < uniform",
    ),
    "cost-outer": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "before == after",
        "before != after",
    ),
    "cost-floor": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "joined < incoming",
        "joined > incoming",
    ),
    "cost-bitmap": (
        "crates/compiler/src/v4_materialize/governed/reduction.rs",
        "(terms + 32) / 32",
        "(terms + 64) / 32",
    ),
    "cost-entry": (
        "crates/compiler/src/v4_materialize/governed/reduction.rs",
        "1 + columns",
        "2 + columns",
    ),
    "cost-bits": (
        "crates/compiler/src/v4_materialize/governed/reduction.rs",
        "bitmap <= linked",
        "bitmap > linked",
    ),
    "cost-absent": (
        "crates/compiler/src/v4_materialize/governed/reduction.rs",
        "!seen && (!count || bound)",
        "!seen && (count || bound)",
    ),
    "cost-turns": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "free / 20 + 1",
        "free / 16 + 1",
    ),
    "cost-pivotslot": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "fn pivot_slot_matches(slot: usize, other: usize) -> bool {\n    slot == other",
        "fn pivot_slot_matches(slot: usize, other: usize) -> bool {\n    slot <= other",
    ),
    "cost-headmin": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "Cell::Fixed(id) => id,\n        Cell::Var(_) => 0,",
        "Cell::Fixed(id) => id,\n        Cell::Var(_) => 1,",
    ),
    "cost-headvisits": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "let prior = rising.saturating_sub(1);",
        "let prior = rising.saturating_sub(2);",
    ),
    "cost-headlookup": (
        "crates/compiler/src/v4_materialize/governed.rs",
        ".matching(s, p, o, None, View::Closure)\n            .size_hint()",
        ".matching(p, s, o, None, View::Closure)\n            .size_hint()",
    ),
    "cost-frontierprefix": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "pivot.is_some_and(|p| level < p)",
        "pivot.is_some_and(|p| level > p)",
    ),
    "cost-feed": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "head == body\n}",
        "head != body\n}",
    ),
    "cost-empty": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "rules && width == 0",
        "rules && width <= 1",
    ),
    "cost-price": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "2 * probes + rows",
        "1 * probes + rows",
    ),
    "cost-head-graph": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "g == DEFAULT_GRAPH || (g as usize) < terms",
        "g != DEFAULT_GRAPH || (g as usize) < terms",
    ),
    "cost-limit": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "self.max_head.is_some_and(|i| self.quad(i) >= q)",
        "self.max_head.is_some_and(|i| self.quad(i) > q)",
    ),
    "cost-headblock-rank": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "self.quad(slots[position - 1] as usize) > key",
        "self.quad(slots[position - 1] as usize) < key",
    ),
    "cost-headblock-work": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "(HEAD_BLOCK * (HEAD_BLOCK + 3)) as u64",
        "(HEAD_BLOCK * (HEAD_BLOCK + 2)) as u64",
    ),
    "cost-headbitmap-address": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "scratch + 5 * (word - heads)",
        "scratch + 4 * (word - heads)",
    ),
    "cost-headbitmap-charge": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "words + 3 * rows",
        "words + 2 * rows",
    ),
    "cost-headbucket-ceil": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "span.div_ceil(heads).min(length)",
        "(span / heads).min(length)",
    ),
    "cost-headprefix": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "            if key < q {\n                low = mid + 1;",
        "            if key > q {\n                low = mid + 1;",
    ),
    "cost-repeat": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "inputs * step",
        "inputs + step",
    ),
    "cost-words": (
        "crates/compiler/src/v4_materialize/governed.rs",
        "6 * rows",
        "7 * rows",
    ),
    "cost-room": (
        "crates/compiler/src/v4_materialize/governed/budget.rs",
        "used <= cap && increment <= cap - used",
        "used <= cap && increment < cap - used",
    ),
    "cost-seek": (
        "crates/compiler/src/v4_materialize/governed/plan.rs",
        "index < scan",
        "index > scan",
    ),
    "cost-choice": (
        "crates/compiler/src/v4_materialize/governed/plan.rs",
        "hash && (!bind || b < a)",
        "hash && (!bind || b > a)",
    ),
    "cost-bucket": (
        "vendor/spareval/src/eval.rs",
        "let slot = remaining - 1;",
        "let slot = remaining / 2;",
    ),
    "cost-resume": (
        "vendor/spareval/src/eval.rs",
        "if slot > 0 {",
        "if slot > 1 {",
    ),
    "cost-fallback": (
        "vendor/spareval/src/eval.rs",
        "if self.optional && resume.is_none() {",
        "if self.optional || resume.is_none() {",
    ),
    "cost-growth": (
        "vendor/spareval/src/control.rs",
        "width *= 2;",
        "width *= 3;",
    ),
    "cost-pass": (
        "vendor/spareval/src/control.rs",
        "while width < n {",
        "while width <= n {",
    ),
    "cost-span": (
        "vendor/spareval/src/control.rs",
        "step_by(width * 2)",
        "step_by(width * 1)",
    ),
    "cost-increment": (
        "crates/reasoner/src/v4/controlled.rs",
        "used.set(n.saturating_add(1));",
        "used.set(n.saturating_add(2));",
    ),
    "cost-delta": (
        "crates/reasoner/src/v4/controlled.rs",
        "self.sort_comparisons.get() - sorts",
        "self.sort_comparisons.get() + sorts",
    ),
    "cost-joins": (
        "crates/reasoner/src/v4/controlled.rs",
        "self.join_candidates.get() - joins",
        "self.join_candidates.get() - 0",
    ),
    "cost-return": (
        "crates/reasoner/src/v4/controlled.rs",
        "if n > live {",
        "if n >= live {",
    ),
    "cost-debt": (
        "crates/reasoner/src/v4/controlled.rs",
        "if scope.buffered.get() != 0 {",
        "if scope.buffered.get() > 1 {",
    ),
    "cost-width": (
        "crates/compiler/src/v4/recent.rs",
        "width != 0 && width <= 128",
        "width != 0 && width < 128",
    ),
    "cost-length": (
        "crates/compiler/src/v4/recent.rs",
        "usize::from(self.used) == key.len()",
        "usize::from(self.used) >= key.len()",
    ),
    "cost-content": (
        "crates/compiler/src/v4/recent.rs",
        "key.len() && &self.bytes[..key.len()] == key",
        "key.len()",
    ),
    "cost-spo-count-fits": (
        "crates/pack/src/v4/index_build.rs",
        "terms != 0 && terms <= rows / 4",
        "terms != 0 && terms < rows / 4",
    ),
    "cost-spo-graph-limit": (
        "crates/pack/src/v4/index_build.rs",
        "fn graph_run_limit() -> usize {\n    64",
        "fn graph_run_limit() -> usize {\n    63",
    ),
    "cost-radix-span": (
        "crates/pack/src/v4/index_build.rs",
        "    distance < rows / 4",
        "    distance <= rows / 4",
    ),
    "cost-radix-byte": (
        "crates/pack/src/v4/index_build.rs",
        "usize::from(key.to_le_bytes()[byte])",
        "usize::from(key.to_le_bytes()[0])",
    ),
    "cost-indexwidth": (
        "crates/pack/src/v4/index_build.rs",
        "fn index_width() -> usize {\n    4096",
        "fn index_width() -> usize {\n    4097",
    ),
    "cost-dense": (
        "crates/pack/src/v4/index_build.rs",
        "terms <= rows / 8",
        "terms < rows / 8",
    ),
    "cost-tick": (
        "crates/pack/src/v4/index_build.rs",
        "value + 1",
        "value + 2",
    ),
    "cost-prefix": (
        "crates/pack/src/v4/index_build.rs",
        "start + size",
        "start + size + 1",
    ),
    "cost-object": (
        "crates/pack/src/v4/index_build.rs",
        "let object = 3;",
        "let object = 2;",
    ),
    "cost-predicate": (
        "crates/pack/src/v4/index_build.rs",
        "let predicate = 2;",
        "let predicate = 1;",
    ),
}

decision_modules = {
    "cost-both": "crates/compiler/src/v4_materialize/governed/PredicateProof",
    "cost-either": "crates/compiler/src/v4_materialize/governed/PredicateProof",
    "cost-ops": "crates/compiler/src/v4_materialize/governed/PredicateProof",
    "cost-blocksize": "crates/compiler/src/v4_materialize/governed/BlockProof",
    "cost-stable": "crates/compiler/src/v4_materialize/governed/BlockProof",
    "cost-copies": "crates/compiler/src/v4_materialize/governed/BlockProof",
    "cost-decode": "crates/compiler/src/v4_materialize/governed/BlockProof",
    "cost-attempt": "crates/compiler/src/v4_materialize/governed/AdmissionProof",
    "cost-rulebytes": "crates/compiler/src/v4_materialize/governed/RuleByteAdmissionProof",
    "cost-reclaim": "crates/compiler/src/v4_materialize/governed/RetryProof",
    "cost-water": "crates/compiler/src/v4_materialize/governed/RetryProof",
    "cost-batch": "crates/compiler/src/v4_materialize/governed/BatchProof",
    "cost-penalty": "crates/compiler/src/v4_materialize/governed/HybridProof",
    "cost-freed": "crates/compiler/src/v4_materialize/governed/HybridProof",
    "cost-outputedge": "crates/reasoner/src/v4/OutputCostProof",
    "cost-unionwindow": "crates/pack/src/v4/matching_kernel/SearchCostProof",
    "cost-position": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-scale": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-mean": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-singleton": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-prefix-limit": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-prefix-strata": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-prefix-hash": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-overlap-budget": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-overlap-equal": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-hash-entry": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-hash-probe-quote": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-raise": "crates/compiler/src/v4_materialize/governed/SampleProof",
    "cost-outer": "crates/compiler/src/v4_materialize/governed/OptionalProof",
    "cost-floor": "crates/compiler/src/v4_materialize/governed/OptionalProof",
    "cost-bitmap": "crates/compiler/src/v4_materialize/governed/DistinctProof",
    "cost-entry": "crates/compiler/src/v4_materialize/governed/DistinctProof",
    "cost-bits": "crates/compiler/src/v4_materialize/governed/DistinctProof",
    "cost-absent": "crates/compiler/src/v4_materialize/governed/DistinctProof",
    "cost-turns": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-frontierprefix": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-pivotslot": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-headmin": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-headvisits": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-headlookup": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-feed": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-empty": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-price": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-head-graph": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-limit": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-headprefix": "crates/compiler/src/v4_materialize/governed/HeadRunsProof",
    "cost-headblock-rank": "crates/compiler/src/v4_materialize/governed/HeadBlocksProof",
    "cost-headblock-work": "crates/compiler/src/v4_materialize/governed/HeadBlocksProof",
    "cost-headbitmap-address": "crates/compiler/src/v4_materialize/governed/HeadBitmapProof",
    "cost-headbitmap-charge": "crates/compiler/src/v4_materialize/governed/HeadBitmapProof",
    "cost-headbucket-ceil": "crates/compiler/src/v4_materialize/governed/HeadBucketProof",
    "cost-repeat": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-words": "crates/compiler/src/v4_materialize/governed/ForecastProof",
    "cost-room": "crates/compiler/src/v4_materialize/governed/GovernorProof",
    "cost-seek": "crates/compiler/src/v4_materialize/governed/StrategyProof",
    "cost-choice": "crates/compiler/src/v4_materialize/governed/StrategyProof",
    "cost-bucket": "crates/reasoner/src/v4/HashJoinCostProof",
    "cost-resume": "crates/reasoner/src/v4/HashJoinCostProof",
    "cost-fallback": "crates/reasoner/src/v4/HashJoinCostProof",
    "cost-growth": "crates/reasoner/src/v4/SortCostProof",
    "cost-pass": "crates/reasoner/src/v4/SortCostProof",
    "cost-span": "crates/reasoner/src/v4/SortCostProof",
    "cost-increment": "crates/reasoner/src/v4/StageCostProof",
    "cost-delta": "crates/reasoner/src/v4/StageCostProof",
    "cost-joins": "crates/reasoner/src/v4/StageCostProof",
    "cost-return": "crates/reasoner/src/v4/RequestCostProof",
    "cost-debt": "crates/reasoner/src/v4/RequestCostProof",
    "cost-width": "crates/compiler/src/v4/RecentCostProof",
    "cost-length": "crates/compiler/src/v4/RecentCostProof",
    "cost-content": "crates/compiler/src/v4/RecentCostProof",
    "cost-dense": "crates/pack/src/v4/IndexCostProof",
    "cost-spo-count-fits": "crates/pack/src/v4/IndexPrimaryProof",
    "cost-spo-graph-limit": "crates/pack/src/v4/IndexPrimaryProof",
    "cost-radix-span": "crates/pack/src/v4/IndexRadixProof",
    "cost-radix-byte": "crates/pack/src/v4/IndexRadixProof",
    "cost-indexwidth": "crates/pack/src/v4/IndexBudgetProof",
    "cost-tick": "crates/pack/src/v4/IndexCostProof",
    "cost-prefix": "crates/pack/src/v4/IndexCostProof",
    "cost-object": "crates/pack/src/v4/IndexCostProof",
    "cost-predicate": "crates/pack/src/v4/IndexCostProof",
    "cost-guard": "crates/compiler/src/v4_materialize/WorkCostProof",
    "cost-variable": "crates/compiler/src/v4_materialize/WorkCostProof",
    "cost-seedcopy": "crates/compiler/src/v4_materialize/SeedCostProof",
    "cost-trim": "crates/compiler/src/v4/BuildCostProof",
    "cost-domain": "crates/pack/src/v4/ReadCostProof",
    "cost-bind": "crates/pack/src/v4/ReadCostProof",
    "cost-window": "crates/pack/src/v4/StreamCostProof",
    "cost-accept": "crates/pack/src/v4/StreamCostProof",
    "cost-column": "crates/pack/src/v4/StreamCostProof",
    "cost-normalizebudget": "crates/compiler/src/v4/BuildBudgetProof",
    "cost-compactbudget": "crates/compiler/src/v4/BuildBudgetProof",
    "cost-wordreservation": "crates/compiler/src/v4/BuildBudgetProof",
    "cost-sortwindow": "crates/compiler/src/v4/BuildSortProof",
    "cost-scanwindow": "crates/compiler/src/v4_materialize/SaturationControlProof",
    "cost-frontierwindow": "crates/compiler/src/v4_materialize/CheckedFrontierProof",
    "cost-frontierreserve": "crates/compiler/src/v4_materialize/CheckedFrontierProof",
    "cost-frontierrow": "crates/compiler/src/v4_materialize/CheckedFrontierProof",
    "cost-frontierrehash": "crates/compiler/src/v4_materialize/CheckedFrontierProof",
    "cost-frontiersuffix": "crates/compiler/src/v4_materialize/CheckedFrontierProof",
    "cost-wordwindow": "crates/compiler/src/v4/WordOrderProof",
    "cost-wordoutput": "crates/compiler/src/v4/WordOrderProof",
    "cost-iriframe": "crates/compiler/src/v4/SourceSpellingProof",
    "cost-rawquote": "crates/compiler/src/v4/SourceSpellingProof",
    "cost-localtermcount": "crates/compiler/src/v4/SourceSpellingProof",
    "cost-validationwindow": "crates/pack/src/v4/ValidationBudgetProof",
    "cost-dictionaryblank": "crates/pack/src/v4/ValidationBudgetProof",
    "cost-prepare": "crates/compiler/src/v4/frozen_input/PrepareProof",
    "cost-savebytes": "crates/pack/src/v4/SaveControlProof",
    "cost-cut": "crates/pack/src/v4/matching_kernel/SearchCostProof",
    "cost-page": "crates/pack/src/v4/SpaceCostProof",
    "cost-wire": "crates/pack/src/v4/SpaceCostProof",
    "cost-runtime-ceiling": "crates/reasoner/src/v4/RuntimeBudgetProof",
    "cost-class-width": "crates/reasoner/src/v4/RuntimeBudgetProof",
    "cost-public-slot": "crates/reasoner/src/v4/OutputCostProof",
    "cost-meter": "crates/reasoner/src/v4/MeterCostProof",
    "decision-01list": "crates/compiler/src/v4_materialize/ProfileSeedProof",
    "decision-03pair": "crates/compiler/src/v4/ProjectionProof",
    "decision-11stop": "crates/reasoner/src/v4/StopProof",
    "decision-12fp": "crates/compiler/src/v4_materialize/ReplayProof",
    "decision-13axis": "src/scenario/WorldProof",
    "decision-16side": "src/diff/DeltaProof",
    "decision-16flip": "src/diff/DeltaProof",
    "decision-01": "crates/compiler/src/v4_materialize/ProfileSeedProof",
    "decision-02": "crates/compiler/src/v4/PrefixProof",
    "decision-03": "crates/compiler/src/v4/ProjectionProof",
    "decision-04": "src/identity/InspectProof",
    "decision-05": "src/artifact/InventoryProof",
    "decision-06": "src/query/LocalProof",
    "decision-07": "crates/reasoner/src/parameters/TablesProof",
    "decision-08": "src/engine/ReservationProof",
    "decision-09": "src/shacl/SiblingsProof",
    "decision-09report": "src/shacl/SiblingsProof",
    "decision-09cache-key": "src/shacl/SiblingsProof",
    "decision-09cache-report": "src/shacl/SiblingsProof",
    "decision-09cache": "src/shacl/SiblingsProof",
    "decision-09sort": "src/shacl/SiblingsProof",
    "decision-09focus": "src/shacl/SiblingsProof",
    "cost-shacl-list-room": "src/shacl/WireReportProof",
    "cost-shacl-wire-size": "src/shacl/WireReportProof",
    "cost-shacl-wire-order": "src/shacl/WireReportProof",
    "decision-10focus": "src/engine/EdgeProof",
    "decision-10tag": "src/engine/EdgeProof",
    "decision-10": "src/engine/EdgeProof",
    "decision-11": "crates/reasoner/src/v4/StopProof",
    "decision-12": "crates/compiler/src/v4_materialize/ReplayProof",
    "decision-13": "src/scenario/WorldProof",
    "decision-14": "crates/compiler/src/v4_materialize/ReuseProof",
    "decision-16": "src/diff/DeltaProof",
}

decision_witnesses = {
    "decision-09cache-key": "counter09cache_key",
    "decision-09cache-report": "counter09cache_report",
    "cost-runtime-ceiling": "counterruntimeceiling",
    "cost-class-width": "counterclasswidth",
    "cost-public-slot": "counterpublicslot",
    "cost-prefix-limit": "counterprefixlimit",
    "cost-prefix-strata": "counterprefixstrata",
    "cost-prefix-hash": "counterprefixhash",
    "cost-overlap-budget": "counteroverlapbudget",
    "cost-overlap-equal": "counteroverlapequal",
    "cost-hash-entry": "counterbucketentry",
    "cost-hash-probe-quote": "counterbucketprobe",
    "cost-headblock-rank": "counterblockrank",
    "cost-headblock-work": "counterblockwork",
    "cost-headbitmap-address": "counterbitmapaddress",
    "cost-headbitmap-charge": "counterbitmapcharge",
    "cost-headbucket-ceil": "counterheadbucket",
    "cost-shacl-list-room": "counter09list",
    "cost-shacl-wire-size": "counter09wire",
    "cost-shacl-wire-order": "counter09wire_focus",
    "cost-spo-count-fits": "counterspocount",
    "cost-spo-graph-limit": "countergraphlimit",
    "cost-radix-span": "counterspan",
    "cost-radix-byte": "counterbyte",
}

rule_cases = {
    "index-prior", "index-po", "index-partial", "index-extra",
    "rule-constants-column",
    "rule-quoted", "rule-subject",
    "rule-admission-size", "rule-plan-arity", "rule-plan-body",
    "rule-batch-start", "rule-batch-error", "rule-canonical", "rule-text-column",
    "rule-text-token", "bucket-append-row", "bucket-existing",
    "binding", "bucket-insert", "bucket-key", "bucket-read", "candidate", "rollback",
    "rule-filter", "rule-head", "rule-pivot", "rule-join-rollback", "rule-all-pivots",
    "rule-seed", "rule-fresh", "rule-round", "rule-silent-error", "rule-frontier",
    "rule-slot-plan", "rule-head-admission", "rule-atom-frame", "rule-atom-encoding",
    "rule-filter-name", "rule-fresh-id",
}

pack_cases = {
    "pack-assemble", "pack-borrow",
    "bitmap-encode", "bitmap-padding", "provenance-duplicate", "provenance-inferred",
    "midpoint", "iterator", "adapter", "index", "index-reject-valid", "union", "union-omit-object",
}

standalone = {
    **{k: "pulls" for k in cases if k.startswith("pull-")},
    **{k: "compiler" for k in cases if k.startswith("ids-")},
    **{k: "wire" for k in cases if k.startswith(("compact-", "frame-", "body-"))},
    **{k: "manifest" for k in cases if k.startswith(("publication-", "isolation-", "charge-"))},
    **{k: "shacl" for k in cases if k.startswith(("report-", "targets-", "path-", "constraint-", "eval-"))},
    **{k: "dataset" for k in cases if k.startswith(("overlay-", "dataset-", "policy-"))},
    **{k: "query" for k in cases if k.startswith("query-")},
    "section-end": "wire",
    "manifest-digest": "manifest",
    "manifest-metadata": "manifest",
    "frozen-digest": "frozen-input",
    "frozen-observed-digest": "frozen-input",
    "frozen-base": "frozen-input",
}

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--shard", type=int, nargs=2, metavar=("INDEX", "COUNT"), default=(1, 1))
index, count = parser.parse_args().shard
if not 1 <= index <= count <= len(cases):
    parser.error("expected 1 <= INDEX <= COUNT <= number of cases")

pull_targets = {
    "pull-named-advance": "named",
    "pull-added-filter": "added",
    "pull-base-advance": "base",
    "pull-prefetch": "append",
    "pull-restart": "append",
    "pull-drop-tail": "append",
}

rejected = []
# Each runner edits an isolated checkout. With no arguments, run all cases.
for kind, (filename, before, after) in list(cases.items())[index - 1::count]:
    path = Path(filename)
    original = path.read_text()
    if original.count(before) != 1:
        raise SystemExit(f"{kind}: expected a unique mutation site")
    check, envvar = (
        (["crates/compiler/src/v4_materialize/check.sh"], "RULE_PROOF_OUT")
        if kind in rule_cases
        else (["crates/pack/src/v4/matching_kernel/check.sh"], "PACK_PROOF_OUT")
        if kind in pack_cases
        else (["scripts/check-lean-source.sh", standalone.get(kind, kind)], "CORE_PROOF_OUT")
    )
    extra = {}
    if kind.startswith("api-"):
        extra["EXPECTED_ROUTE"] = kind.split("-")[1]
        check = ["scripts/check-lean-api.sh"]
    if kind.startswith("rebuild-"):
        check = ["scripts/check-lean-rebuild.sh"]
    if kind in decision_modules:
        check = ["scripts/check-lean-decisions.sh", decision_modules[kind]]
    if kind.startswith("walk-"):
        check = ["scripts/check-lean-traversal.sh"]
    print(f"Require rejection of {kind} mutation", flush=True)
    try:
        path.write_text(original.replace(before, after))
        digest = sha256(path.read_bytes()).hexdigest()
        diagnostics = {}
        chain_control = kind in ("isolation-query-replace", "isolation-query-partial")
        if chain_control or kind in decision_modules or kind.startswith(("pull-", "charge-", "rebuild-")):
            diagnostics = dict(stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        result = subprocess.run(
            check,
            env={**os.environ, **extra, envvar: str(Path.cwd() / "target" / f"source-mutant-{kind}")},
            check=False, **diagnostics,
        )
        if diagnostics:
            print(result.stdout, end="")
        if result.returncode != 41:
            raise SystemExit(f"{kind}: expected proof rejection (41), got {result.returncode}")
        if kind.startswith("rebuild-"):
            check_failed_goal("rejects_changes", result.stdout,
                              Path("src/delivery/RebuildProof.lean"),
                              ("Tactic `decide` proved that the proposition",))
        elif kind in decision_modules:
            witness = decision_witnesses.get(kind, "counter" + kind.split("-")[1])
            check_failed_goal(witness, result.stdout,
                              Path(decision_modules[kind] + ".lean"),
                              ("Tactic `decide` proved that the proposition",))
        elif chain_control:
            check_chain_failure(result.stdout, Path("src/engine/IsolationProof.lean"))
        elif kind.startswith("charge-"):
            check_charge_failure(result.stdout, Path("src/engine/ChargeProof.lean"))
        elif kind.startswith("pull-"):
            check_pull_failure(pull_targets[kind], result.stdout,
                               Path("crates/reasoner/src/v4/PullProof.lean"))
    finally:
        path.write_text(original)
    rejected.append([kind, digest])

# Only emit after every proof rejected its change and the sources were restored.
if os.getenv("GITHUB_OUTPUT"):
    with open(os.environ["GITHUB_OUTPUT"], "a") as out:
        print(f"shard_{index}={json.dumps(rejected, separators=(',', ':'))}", file=out)
