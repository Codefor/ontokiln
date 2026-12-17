"""End-to-end tests including the byte digest and Lean JSON adapter."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
RUNNER = [arg for arg in sys.argv if arg in ("--direct", "--native")]


class Replay(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.paths = []
        for name in ("context.json", "target.json", "certificate.json"):
            copy = Path(tmp.name, name)
            copy.write_bytes((HERE / name).read_bytes())
            self.paths.append(copy)
        self.context, self.goal, self.proof = self.paths
        self.cert = json.loads(self.proof.read_bytes())

    def expect(self, status, code, *flags):
        result = subprocess.run(
            [sys.executable, HERE / "check.py", *RUNNER, *self.paths, *flags],
            capture_output=True, text=True, timeout=60,
        )
        self.assertEqual((result.stdout.strip(), result.returncode), (status, code), result.stderr)

    def test_example_and_step_budget(self):
        self.expect("accepted", 0, "--limit", "3")
        self.expect("exhausted", 3, "--limit", "2")

    def test_context_bytes(self):
        self.context.write_bytes(self.context.read_bytes() + b"\n")
        self.expect("invalid", 1)

    def test_target_graph(self):
        goal = json.loads(self.goal.read_bytes())
        goal[0] = "urn:other"
        self.goal.write_text(json.dumps(goal))
        self.expect("invalid", 1)

    def test_mismatched_binding(self):
        self.cert["steps"][2]["bindings"][1][1] = "urn:C"
        self.proof.write_text(json.dumps(self.cert))
        self.expect("invalid", 1)

    def test_forged_source(self):
        self.cert["steps"][1]["document"] = "D1"
        self.proof.write_text(json.dumps(self.cert))
        self.expect("invalid", 1)

    def test_unsupported_profile(self):
        data = self.context.read_bytes().replace(b"transitive-iri-v1", b"unknown")
        self.context.write_bytes(data)
        self.cert["sha256"] = hashlib.sha256(data).hexdigest()
        self.proof.write_text(json.dumps(self.cert))
        self.expect("unsupported", 2)

    def test_duplicate_key_and_oversized_input(self):
        self.proof.write_bytes(b'{"steps":[],"steps":[]}')
        self.expect("invalid", 1)
        self.proof.write_bytes(b" " * 65537)
        self.expect("exhausted", 3)


if __name__ == "__main__":
    for arg in RUNNER:
        sys.argv.remove(arg)
    unittest.main()
