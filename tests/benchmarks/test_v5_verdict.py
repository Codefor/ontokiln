"""Negative controls for the recorded v0.5.0 evidence."""
import json
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

BENCHMARKS = Path(__file__).resolve().parents[2] / "benchmarks"
sys.path.insert(0, str(BENCHMARKS))
from v5_verdict import verify


class VerdictTests(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name) / "v5"
        shutil.copytree(BENCHMARKS / "v5", self.root)

    def edit(self, name, mutate):
        path = self.root / (name + ".json")
        data = json.loads(path.read_text())
        mutate(data)
        path.write_text(json.dumps(data))

    def test_missing_size_blocks(self):
        (self.root / "compare1000000.json").unlink()
        verdict = verify(self.root)
        self.assertIn("compare1000000", verdict["missing"])
        self.assertEqual(verdict["measured_gates"], "blocked")

    def test_empty_evidence_rejected(self):
        self.edit("runtime", dict.clear)
        with self.assertRaisesRegex(ValueError, "empty or invalid evidence runtime"):
            verify(self.root)

    def test_changed_binary_rejected(self):
        self.edit("compare100000", lambda d: d["candidate"].update(binary_sha256="other"))
        with self.assertRaisesRegex(ValueError, "unexpected resident binary"):
            verify(self.root)

    def test_different_query_rejected(self):
        def change(d):
            q = d["guarded"][0]["queries"]
            q["substitute"] = q.pop("point")
        self.edit("runtime", change)
        with self.assertRaisesRegex(ValueError, "runtime coverage"):
            verify(self.root)

    def test_skipped_work_check_blocks(self):
        self.edit("runtime", lambda d: d["guarded"][0]["queries"]["point"].update(
            one_less_work="pass"))
        self.assertIn("runtime 100000 point", verify(self.root)["failed"])

    def test_missing_witness_blocks(self):
        self.edit("runtime", lambda d: d["governed"]["candidate-orders"].update(
            reference_feasible=1, complete_with_reference=1))
        self.assertIn("candidate-orders", verify(self.root)["failed"])

    def test_tight_overrun_blocks(self):
        def overrun(d):
            row = d["recursive"]["candidate-wide-head"]
            row["tight_usage"]["peak_bytes"] = row["tight_envelope"]["reservation"] + 1
        self.edit("runtime", overrun)
        self.assertIn("candidate-wide-head tight_usage", verify(self.root)["failed"])

    def test_changed_pack_detected(self):
        self.edit("chain-capacity", lambda d: d["cand1000000"]["inventory"].update(
            sha256="0" * 64))
        self.assertIn("chain Pack mismatch 1000000", verify(self.root)["failed"])

    def test_inflated_address_limit_rejected(self):
        self.edit("mixed-capacity", lambda d: d["mixcandidate-1000000"].update(
            address_limit_mib=6500))
        with self.assertRaisesRegex(ValueError, "mixed protocol changed"):
            verify(self.root)

    def test_edited_ratio_rejected(self):
        self.edit("compare100000", lambda d: d["candidate_over_base"].update(rss_kib=0))
        with self.assertRaisesRegex(ValueError, "ratio mismatch"):
            verify(self.root)


if __name__ == "__main__":
    unittest.main()
