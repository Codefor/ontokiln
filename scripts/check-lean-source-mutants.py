"""Require Lean to reject incompatible changes to current production Rust."""
import os
from pathlib import Path
import subprocess

cases = {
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
    "dataset": (
        "crates/reasoner/src/v4/dataset_route.rs",
        "Scope::AllNamed if pack_terms => Route::AllNamed,",
        "Scope::AllNamed if pack_terms => Route::DefaultUnion,",
    ),
    "shacl": (
        "src/shacl/budget.rs",
        "depth > max_depth",
        "depth >= max_depth",
    ),
}

rule_cases = {
    "binding", "bucket-insert", "bucket-key", "bucket-read", "candidate", "rollback",
    "rule-filter", "rule-head", "rule-pivot", "rule-join-rollback", "rule-all-pivots",
    "rule-seed", "rule-fresh", "rule-round", "rule-frontier",
    "rule-slot-plan", "rule-head-admission", "rule-atom-frame", "rule-atom-encoding",
    "rule-filter-name", "rule-fresh-id",
}

pack_cases = {"bitmap-encode", "bitmap-padding", "provenance-duplicate", "provenance-inferred"}

standalone = {
    "section-end": "wire",
    "manifest-digest": "manifest",
    "manifest-metadata": "manifest",
    "frozen-digest": "frozen-input",
    "frozen-base": "frozen-input",
}

for kind, (filename, before, after) in cases.items():
    path = Path(filename)
    original = path.read_text()
    assert original.count(before) == 1
    check, envvar = (
        (["crates/compiler/src/v4_materialize/check.sh"], "RULE_PROOF_OUT")
        if kind in rule_cases
        else (["crates/pack/src/v4/matching_kernel/check.sh"], "PACK_PROOF_OUT")
        if kind in pack_cases
        else (["scripts/check-lean-source.sh", standalone.get(kind, kind)], "CORE_PROOF_OUT")
    )
    print(f"Require rejection of {kind} mutation", flush=True)
    try:
        path.write_text(original.replace(before, after))
        result = subprocess.run(
            check,
            env={**os.environ, envvar: str(Path.cwd() / "target" / f"source-mutant-{kind}")},
            check=False,
        )
        if result.returncode != 41:
            raise SystemExit(f"{kind}: expected proof rejection (41), got {result.returncode}")
    finally:
        path.write_text(original)
