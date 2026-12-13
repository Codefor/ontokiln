"""Negative controls for the inventory, independent of the Rust mutants."""
from pathlib import Path
import runpy
import unittest

import core_obligations as obligations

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
                "src/Spec.lean": "import Std",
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
            for changed in ("src/Spec.lean", "src/helper.rs"):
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

    def test_duplicate_approval(self):
        row = "src/query/RequestProof Request.Source.run_correct " + "a" * 64
        with self.assertRaises(ValueError):
            obligations.approved(row + "\n" + row)

    def test_smaller_denominator(self):
        changed = {m: e for m, e in entries.items() if e[0] != "Q3"}
        self.reject(data=changed, text="\n".join(x for x in doc.splitlines() if not x.startswith("| Q3 |")))


if __name__ == "__main__":
    unittest.main()
