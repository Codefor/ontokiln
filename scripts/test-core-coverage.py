"""Negative controls for the inventory, independent of the Rust mutants."""
from hashlib import sha256
import json
from pathlib import Path
import runpy
import unittest
from unittest.mock import patch

import core_obligations as obligations
import engine_api
import spec_matrix

gate = runpy.run_path(str(Path(__file__).with_name("check-core-coverage.py")))
entries = gate["inventory"](Path(gate["REGISTRY"]).read_text())
doc = Path("docs/core-coverage.md").read_text()
owners = {e[2] for e in entries.values()} | gate["BOUNDARIES"]
modules = set(entries) | gate["ANNEAL"]


class CoverageTests(unittest.TestCase):
    def reject(self, data=entries, text=doc, rust=owners, files=modules):
        with self.assertRaises(ValueError):
            gate["validate"](data, text, rust, files, entries)

    def test_downgrade(self):
        self.reject(text=doc.replace("[源码]", "[部分]", 1))

    def test_unregistered(self):
        self.reject(rust=owners | {"src/unregistered.rs"})
        self.reject(files=modules | {"src/NewProof"})

    def test_removed_subproof(self):
        changed = dict(entries)
        key = "src/shacl/EvaluationProof"
        changed[key] = (*changed[key][:3], ["native_correct"])
        self.reject(data=changed)

    def test_same_theorem_name_in_a_different_module_cannot_hide_removal(self):
        changed = dict(entries)
        key = "crates/compiler/src/v4_materialize/HeadProof"
        changed[key] = (*changed[key][:3], ["instantiate_correct"])
        self.reject(data=changed)

    def test_compiled_inputs_include_transitive_specs_and_rust_sources(self):
        from os import utime
        from tempfile import TemporaryDirectory
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "src").mkdir()
            files = {
                "src/Proof.lean": "import src.Helper",
                "src/Helper.lean": "import src.Spec",
                "src/Spec.lean": "import Outside",
                "Outside.lean": "import Std",
                "src/helper.rs": "",
                "src/other.rs": "",
                "src/Proof.olean": "compiled",
            }
            for filename, content in files.items():
                path = root / filename
                path.write_text(content)
                utime(path, (1, 1))
            owners = {"src/Helper": "src/helper.rs"}
            fresh = gate["fresh"]
            args = (root / "src/Proof.olean", "src/Proof", owners, root)
            self.assertTrue(fresh(*args))
            for changed in ("src/Spec.lean", "src/helper.rs", "Outside.lean"):
                utime(root / changed, (3, 3))
                self.assertFalse(fresh(*args))
                utime(root / changed, (1, 1))
            utime(root / "src/other.rs", (3, 3))
            self.assertTrue(fresh(*args))

    def test_duplicate_or_rebound_obligation(self):
        with self.assertRaises(ValueError):
            gate["inventory"]("Q3 query Proof src/query.rs run_correct run_correct")
        changed = dict(entries)
        module = "src/query/RequestProof"
        key, _, owner, names = changed[module]
        changed[module] = key, "shacl", owner, names
        self.reject(data=changed)

    def test_same_name_true_is_not_a_substitute(self):
        with self.assertRaises(ValueError):
            gate["check_declarations"]("theorem derived_columns_correct : True := by trivial",
                                       "Q3", "RequestProof", ["derived_columns_correct"])

    def test_incomplete_or_changed_type_inventory(self):
        expected = obligations.approved(Path(obligations.LOCK).read_text())
        obligations.check_lock(entries, expected)
        slot = ("src/query/RequestProof", "derived_columns_correct")
        missing = dict(expected)
        del missing[slot]
        with self.assertRaises(ValueError):
            obligations.check_lock(entries, missing)
        changed = dict(expected)
        changed[slot] = expected[slot][0], "0" * 64
        with self.assertRaises(ValueError):
            obligations.compare(expected, changed)
        with self.assertRaises(ValueError):
            obligations.check_lock(entries, changed, expected)

    def test_protect_specification_dependencies(self):
        original = obligations.read_specs(Path(obligations.SPECS).read_text())
        slot = ("crates/compiler/src/v4/term_remap", "TermRemap.At")
        missing = dict(original)
        del missing[slot]
        for edited in (missing, {**original, slot: "0" * 64}):
            with self.assertRaisesRegex(ValueError, "TermRemap.At"):
                obligations.check_specs(original, edited, allow_additions=True)
        extra = {**original, ("src/Model", "Extra"): "f" * 64}
        obligations.check_specs(original, extra, allow_additions=True)
        with self.assertRaisesRegex(ValueError, "Extra"):
            obligations.check_specs(original, extra)

    def test_duplicate_or_invalid_spec_approval(self):
        row = "src/Model\tTermRemap.At\t" + "a" * 64
        for bad in (row + "\n" + row, row[:-1], row + "g"):
            with self.assertRaises(ValueError):
                obligations.read_specs(bad)

    def test_template_cannot_borrow_the_chain_charge_edge(self):
        group = obligations.approved(Path(obligations.LOCK).read_text())
        charge = ("rust", "ManifestRust", "ontokiln.engine.charge_derived")

        def capture(lean, paths, roots, specs, edges, required):
            key, = roots
            edges.add(("rust", "DatasetRust", "ontokiln_reasoner.v4.overlay.build"))
            if key[1] == "chain_answers":
                edges.add(("rust", "ManifestRust", "ontokiln.engine.isolation.derive"))
                edges.add(charge)
            else:
                edges.add(("rust", "FullPack", "ontokiln_pack.v4.matching.PackV4.matching"))
            return {key: group[key]}, {}

        with patch.object(obligations, "inspect_group", capture):
            with self.assertRaisesRegex(ValueError, "fresh_answers.*charge_derived"):
                obligations.inspect_deliveries(None, [], {}, group, set())

    def test_construct_chain_must_reach_its_own_rust_loop(self):
        group = obligations.approved(Path(obligations.LOCK).read_text())
        derive = ("rust", "ManifestRust", "ontokiln.engine.isolation.derive")

        def capture(lean, paths, roots, specs, edges, required):
            key, = roots
            edges.update({
                ("rust", "DatasetRust", "ontokiln_reasoner.v4.overlay.build"),
                ("rust", "FullPack", "ontokiln_pack.v4.matching.PackV4.matching"),
                ("rust", "ManifestRust", "ontokiln.engine.charge_derived"),
            })
            if key[1] == "construct_answers":
                self.assertIn(("src/query/ConstructChain", "RDF.Fresh.carry"), required)
            else:
                edges.add(derive)
            return {key: group[key]}, {}

        with patch.object(obligations, "inspect_group", capture):
            with self.assertRaisesRegex(ValueError, "construct_answers.*isolation.derive"):
                obligations.inspect_deliveries(None, [], {}, group, set())

    def test_shacl_batch_cannot_borrow_solutions_from_another_proof(self):
        group = obligations.approved(Path(obligations.LOCK).read_text())

        def capture(lean, paths, roots, specs, edges, required):
            key, = roots
            self.assertIn(("src/shacl/RdfValidation", "RDF.Validation.report"), required)
            edges.add(("rust", "ShaclRust", "ontokiln.shacl.report.aggregate"))
            return {key: group[key]}, {}

        with patch.object(obligations, "inspect_group", capture):
            with self.assertRaisesRegex(ValueError, "direct_exact.*evaluation.solutions"):
                obligations.inspect_batch(None, [], {}, group, set())

    def test_cached_report_needs_its_own_visit_and_solutions(self):
        group = obligations.approved(Path(obligations.LOCK).read_text())
        for missing in ("budget.evaluate", "report.aggregate", "evaluation.solutions"):
            def capture(lean, paths, roots, specs, edges, required):
                key, = roots
                self.assertIn(("src/shacl/budget", "ShaclBudget.Memo.leave"), required)
                for op in ("budget.evaluate", "report.aggregate", "evaluation.solutions"):
                    if key[1] != "cached_direct_exact" or op != missing:
                        edges.add(("rust", "ShaclRust", "ontokiln.shacl." + op))
                return {key: group[key]}, {}

            with self.subTest(missing=missing), patch.object(obligations, "inspect_group", capture):
                with self.assertRaisesRegex(ValueError, "cached_direct_exact.*" + missing):
                    obligations.inspect_visits(None, [], {}, group, set())

    def test_nested_logic_requires_its_own_scan_decision_and_visits(self):
        group = obligations.approved(Path(obligations.LOCK).read_text())
        calls = [("scan_correct", "constraints.scan"), ("combine_semantics", "constraints.combine"),
                 ("nested_exact", "constraints.combine"), ("nested_exact", "budget.evaluate")]
        sibling_calls = ("constraints.qualifies", "constraints.scan")
        calls.extend(("qualifies_state", op) for op in sibling_calls)
        calls.extend((root, op) for root in ("qualified_step_exact", "qualified_count_exact")
                     for op in (*sibling_calls, "budget.evaluate"))
        calls.append(("bounds_exact", "constraints.outside"))
        calls.extend((root, op) for root in ("qualified_root_exact", "qualified_batch_exact", "ordered_block_exact")
                     for op in (*sibling_calls, "constraints.outside", "constraints.combine", "budget.evaluate"))
        calls.append(("qualified_batch_exact", "report.aggregate"))
        calls.extend(("root_exact", op) for op in ("budget.evaluate", "constraints.combine"))
        calls.extend((root, op) for root in ("aggregate_values_exact", "batch_exact") for op in
                     ("budget.evaluate", "constraints.combine", "report.aggregate"))
        for root, missing in calls:
            def capture(lean, paths, roots, specs, edges, required):
                key, = roots
                if key[1] == "qualifies_state":
                    self.assertIn(("src/shacl/RdfNested", "RDF.Validation.Nested.siblingDecision"), required)
                if key[1] in ("qualified_step_exact", "qualified_count_exact"):
                    self.assertIn(("src/shacl/RdfNested", "RDF.Validation.Nested.qualifiedValue"), required)
                if key[1] == "qualified_count_exact":
                    self.assertIn(("src/shacl/RdfNested", "RDF.Validation.Nested.qualifiedCount"), required)
                    self.assertIn(("src/shacl/ComposedProof", "ComposedSource.handler"), required)
                if key[1] in ("bounds_exact", "qualified_root_exact", "qualified_batch_exact", "ordered_block_exact"):
                    self.assertIn(("src/shacl/RdfComposed", "RDF.Validation.Composed.Qualified.boundRows"), required)
                if key[1] in ("qualified_root_exact", "qualified_batch_exact", "ordered_block_exact"):
                    self.assertIn(("src/shacl/RdfComposed", "RDF.Validation.Composed.Qualified.layer"), required)
                    self.assertIn(("src/shacl/RdfNested", "RDF.Validation.Nested.qualifiedCount"), required)
                    self.assertIn(("src/shacl/ComposedProof", "ComposedSource.Qualified.handler"), required)
                    self.assertIn(("src/shacl/budget", "ShaclBudget.Memo.run"), required)
                if key[1] == "ordered_block_exact":
                    for name in ("graphSiblings", "orderedSiblings"):
                        self.assertIn(("src/shacl/RdfValidation", "RDF.Validation." + name), required)
                    self.assertIn(("src/shacl/ComposedProof", "ComposedSource.Qualified.runBlocks"), required)
                if key[1] == "qualified_batch_exact":
                    self.assertIn(("src/shacl/report", "ShaclReport.expected"), required)
                if key[1] == "batch_exact":
                    for name in ("layer", "one", "sequenceRows", "limit"):
                        self.assertIn(("src/shacl/RdfComposed", "RDF.Validation.Composed." + name), required)
                if key[1] == "aggregate_values_exact":
                    self.assertIn(("src/shacl/RdfNested", "RDF.Validation.Nested.valueRows"), required)
                if key[1] == "nested_exact":
                    for name in ("collect", "invoke", "validate", "Valid"):
                        self.assertIn(("src/shacl/RdfNested", "RDF.Validation.Nested." + name), required)
                for _, op in calls:
                    if key[1] != root or op != missing:
                        edges.add(("rust", "ShaclRust", "ontokiln.shacl." + op))
                return {key: group[key]}, {}

            with self.subTest(root=root, missing=missing), patch.object(obligations, "inspect_group", capture):
                with self.assertRaisesRegex(ValueError, root + ".*" + missing):
                    obligations.inspect_nested(None, [], {}, group, set())

    def test_mixed_chain_requires_both_kinds_and_its_own_budget(self):
        group = obligations.approved(Path(obligations.LOCK).read_text())

        def capture(lean, paths, roots, specs, edges, required):
            key, = roots
            edges.update({
                ("rust", "DatasetRust", "ontokiln_reasoner.v4.overlay.build"),
                ("rust", "FullPack", "ontokiln_pack.v4.matching.PackV4.matching"),
                ("rust", "ManifestRust", "ontokiln.engine.isolation.derive"),
            })
            if key[1] == "mixed_answers":
                for op in ("fromSelect", "construct"):
                    self.assertIn(("src/query/Derived", "RDF.Derived." + op), required)
            else:
                edges.add(("rust", "ManifestRust", "ontokiln.engine.charge_derived"))
            return {key: group[key]}, {}

        with patch.object(obligations, "inspect_group", capture):
            with self.assertRaisesRegex(ValueError, "mixed_answers.*charge_derived"):
                obligations.inspect_deliveries(None, [], {}, group, set())

    def test_reference_controls_share_only_clean_imports(self):
        from tempfile import TemporaryDirectory
        controls = runpy.run_path("scripts/check-spec-controls.py")
        prepare = controls["prepare_imports"]
        imports = controls["REFERENCE_IMPORTS"]
        cases = list(spec_matrix.parse(Path(spec_matrix.REGISTRY).read_text()))
        seen = set()

        def compile_once(args, **kwargs):
            output = args[2]
            self.assertNotIn(output, seen)
            seen.add(output)
            output.touch()

        with TemporaryDirectory() as tmp, patch("subprocess.run", compile_once):
            prepare("lean", Path(tmp), cases)
            expected = {Path(tmp, module + ".olean")
                        for case in cases for module in imports.get(case.model, ())}
            self.assertEqual(seen, expected)
            with patch.dict(imports, {cases[0].model: [cases[0].model]}):
                with self.assertRaisesRegex(ValueError, "own model"):
                    prepare("lean", Path(tmp), cases[:1])

    def test_published_totals_match_registries(self):
        specs = obligations.read_specs(Path(obligations.SPECS).read_text())
        cases = list(spec_matrix.parse(Path(spec_matrix.REGISTRY).read_text()))
        controls = spec_matrix.rust_controls(Path(spec_matrix.RUST_CONTROLS).read_text())
        methods = engine_api.registry(Path(engine_api.REGISTRY).read_text(), {e[0] for e in entries.values()})
        check = gate["check_totals"]
        check(doc, entries, specs, cases, controls, methods)
        for label in ("行为合同", "Engine 公开方法", "证明模块", "必需定理", "其中入口语法检查",
                      "规格依赖声明", "错误规格", "Rust 变体", "其中 API 接线变体"):
            stale = doc.replace(f"| {label} | ", f"| {label} | 9")
            with self.subTest(label=label), self.assertRaisesRegex(ValueError, label):
                check(stale, entries, specs, cases, controls, methods)

    def test_pull_control_requires_a_failed_goal_at_the_expected_theorem(self):
        proof = Path("crates/reasoner/src/v4/PullProof.lean")
        lines = proof.read_text().splitlines()
        location = next(i for i, s in enumerate(lines, 1) if s.startswith("theorem named "))
        error = f"{proof}:{location}:3: error: unsolved goals"
        spec_matrix.check_pull_failure("named", error, proof)
        for bad in (error.replace("unsolved goals", "unknown constant"),
                    error.replace(str(proof), "Other.lean"),
                    error + "\nerror(lean.unknownIdentifier): Unknown identifier"):
            with self.assertRaisesRegex(ValueError, "failed proof"):
                spec_matrix.check_pull_failure("named", bad, proof)
        with self.assertRaisesRegex(ValueError, "failed proof"):
            spec_matrix.check_pull_failure("base", error, proof)

    def test_charge_control_must_reach_the_production_decision(self):
        proof = Path("src/engine/ChargeProof.lean")
        lines = proof.read_text().splitlines()
        pos = next(i for i, line in enumerate(lines, 1) if line.startswith("theorem charge_exact "))
        error = f"{proof}:{pos}:3: error: omega could not prove the goal:"
        spec_matrix.check_charge_failure(error, proof)
        for bad in (error.replace(f":{pos}:", ":1:"), error.replace("omega", "parser"),
                    error + "\nerror(lean.unknownIdentifier): Unknown identifier"):
            with self.assertRaisesRegex(ValueError, "failed proof"):
                spec_matrix.check_charge_failure(bad, proof)

    def test_chain_control_must_reach_the_loop(self):
        proof = Path("src/engine/IsolationProof.lean")
        lines = proof.read_text().splitlines()
        pos = next(i for i, line in enumerate(lines, 1) if line.startswith("private theorem derive_loop "))
        for msg in ("unsolved goals", "Step failed"):
            error = f"{proof}:{pos}:3: error: {msg}"
            spec_matrix.check_chain_failure(error, proof)
            for bad in (error.replace(msg, "Application type mismatch"),
                        error.replace(f":{pos}:", ":1:"), error + "\nUnknown identifier"):
                with self.assertRaisesRegex(ValueError, "failed proof"):
                    spec_matrix.check_chain_failure(bad, proof)

    def test_duplicate_approval(self):
        row = "src/query/RequestProof Request.Source.run_correct " + "a" * 64
        with self.assertRaises(ValueError):
            obligations.approved(row + "\n" + row)

    def test_independent_cases_cover_every_contract(self):
        registry = Path(spec_matrix.REGISTRY).read_text()
        ids = {e[0] for e in entries.values()}
        spec_matrix.validate(registry, ids)
        with self.assertRaisesRegex(ValueError, "Review independent"):
            spec_matrix.validate(registry, ids | {"C99"})
        # Deleting one of several witnesses must fail even when its ID remains.
        without_one = registry.replace("Q3\t", "#Q3\t", 1)
        with self.assertRaisesRegex(ValueError, "Removed independent"):
            spec_matrix.validate(without_one, ids, registry)
        with self.assertRaisesRegex(ValueError, "Duplicate specification"):
            spec_matrix.validate(registry + registry, ids)

    def test_no_paper_witness_or_noop_change(self):
        registry = Path(spec_matrix.REGISTRY).read_text()
        ids = {e[0] for e in entries.values()}
        with self.assertRaisesRegex(ValueError, "witness"):
            spec_matrix.validate(registry.replace("base_policy", "missing_witness"), ids)
        with self.assertRaisesRegex(ValueError, "mutation site"):
            spec_matrix.validate(registry.replace('"s = .nquads"', '"s = .trig"'), ids)

    def test_rust_controls_cannot_be_silently_removed_or_recounted(self):
        registry = Path(spec_matrix.RUST_CONTROLS).read_text()
        cases = spec_matrix.validate_rust(registry)
        with self.assertRaisesRegex(ValueError, "Removed or reassigned"):
            spec_matrix.validate_rust("cases = {}", registry)
        case = repr(cases["api-query-view"])
        for name in ("a", "b"):
            with self.assertRaisesRegex(ValueError, "Duplicate Rust"):
                spec_matrix.rust_controls(f"cases = {{'a': {case}, '{name}': {case}}}")

    def test_retarget_preserves_both_reviewed_endpoints(self):
        registry = Path(spec_matrix.RUST_CONTROLS).read_text()
        for name, (old, new) in spec_matrix.RUST_RETARGETS.items():
            historical = f"cases = {{{name!r}: {old!r}}}"
            self.assertEqual(spec_matrix.validate_rust(registry, historical)[name], new)
            unexpected = (old[0], old[1], "other mutation")
            with self.assertRaisesRegex(ValueError, "Changed approved"):
                spec_matrix.validate_rust(registry, f"cases = {{{name!r}: {unexpected!r}}}")

    def test_same_rust_output_different_anchor_and_mutation_replacement(self):
        # The same edit can be expressed with or without trailing context.
        owner, old, new = spec_matrix.rust_controls(Path(spec_matrix.RUST_CONTROLS).read_text())["midpoint"]
        one = {"first": (owner, old, new)}
        both = {**one, "second": (owner, old + "\n", new + "\n")}
        with self.assertRaisesRegex(ValueError, "Duplicate Rust output"):
            spec_matrix.validate_rust(f"cases = {both!r}")
        changed = {"first": (owner, old, "size -= half + 1;")}
        with self.assertRaisesRegex(ValueError, "Changed approved"):
            spec_matrix.validate_rust(f"cases = {changed!r}", f"cases = {one!r}")

    def test_execution_reports_reject_missing_repeated_or_wrong_files(self):
        entries = spec_matrix.validate_rust(Path(spec_matrix.RUST_CONTROLS).read_text())
        rows = []
        for name, (owner, old, new) in entries.items():
            after = Path(owner).read_bytes().replace(old.encode(), new.encode())
            rows.append([name, sha256(after).hexdigest()])
        groups = {f"shard_{i+1}": json.dumps(rows[i::6]) for i in range(6)}
        spec_matrix.check_receipts(entries, groups, 6)
        missing = dict(groups)
        del missing["shard_6"]
        with self.assertRaisesRegex(ValueError, "shard"):
            spec_matrix.check_receipts(entries, missing, 6)
        part = rows[::6]
        for wrong in (part[:-1], part + part[:1], [part[1]] + part[1:],
                      [[part[0][0], "0" * 64]] + part[1:]):
            with self.assertRaisesRegex(ValueError, "shard_1"):
                spec_matrix.check_receipts(entries, {**groups, "shard_1": json.dumps(wrong)}, 6)

    def test_same_lean_output_different_anchor(self):
        data = Path(spec_matrix.REGISTRY).read_text()
        row = next(line for line in data.splitlines() if "\treserved_graph\t" in line)
        other = row.replace('"destination = sentinel"', '"then destination = sentinel"').replace(
            '"destination = 0"', '"then destination = 0"')
        with self.assertRaisesRegex(ValueError, "Duplicate specification output"):
            spec_matrix.validate(row + "\n" + other, {"C4"})

    def test_engine_binding_is_preserved(self):
        source = Path(engine_api.REGISTRY).read_text()
        ids = {entry[0] for entry in entries.values()}
        old = next(line for line in source.splitlines() if line.startswith("query_bound "))
        for bad in ("", "query_bound Q3 derived", "query_bound Q99 query", old + "\n" + old):
            with self.assertRaisesRegex(ValueError, "Engine"):
                engine_api.registry(source.replace(old, bad), ids, source)

    def test_engine_enumeration_includes_other_impls(self):
        def method(name, vis="public"):
            return {"visibility": vis, "name": name, "inner": {"function": {}}}

        doc = {
            "paths": {"1": {"crate_id": 0, "kind": "struct",
                            "path": ["ontokiln", "engine", "OntologyEngine"]}},
            "index": {
                "1": {"visibility": "public", "inner": {"struct": {"impls": [2, 3, 4]}}},
                "2": {"inner": {"impl": {"trait": None, "items": [5, 6]}}},
                "3": {"inner": {"impl": {"trait": None, "items": []}}},
                "4": {"inner": {"impl": {"trait": {"id": 42}, "items": [7]}}},
                "5": method("query_bound"), "6": method("helper", "crate"),
                "7": method("clone"), "8": method("new_api"),
            },
        }
        methods = {"query_bound": ("Q3", "query")}
        engine_api.compare(methods, doc)
        doc["index"]["3"]["inner"]["impl"]["items"].append(8)
        with self.assertRaisesRegex(ValueError, "new_api"):
            engine_api.compare(methods, doc)
        doc["index"]["2"]["inner"]["impl"]["items"].remove(5)
        with self.assertRaisesRegex(ValueError, "query_bound"):
            engine_api.compare(methods, doc)

    def test_smaller_denominator(self):
        changed = {m: e for m, e in entries.items() if e[0] != "Q3"}
        self.reject(data=changed, text="\n".join(x for x in doc.splitlines() if not x.startswith("| Q3 |")))


if __name__ == "__main__":
    unittest.main()
