"""Negative controls for the inventory, independent of the Rust mutants."""
from pathlib import Path
import runpy
import unittest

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

    def test_smaller_denominator(self):
        changed = {m: e for m, e in entries.items() if e[0] != "Q3"}
        self.reject(data=changed, text="\n".join(x for x in doc.splitlines() if not x.startswith("| Q3 |")))


if __name__ == "__main__":
    unittest.main()
