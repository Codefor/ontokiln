#!/usr/bin/env python3
"""Exercise the Linux process budget using the real CLI and a cancellation control."""

import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import tempfile
import time
import unittest

ADAPTER = Path(__file__).resolve().parents[2] / "scripts" / "run-budgeted.py"
BINARY = Path(sys.argv.pop(1)).resolve()


class ProcessBudget(unittest.TestCase):
    def setUp(self):
        root = tempfile.TemporaryDirectory()
        self.addCleanup(root.cleanup)
        self.root = Path(root.name)
        self.data = self.root / "data"
        self.data.mkdir()
        (self.data / "graph.ttl").write_text(
            "<urn:a> <urn:edge> <urn:b> .\n<urn:b> <urn:edge> <urn:c> .\n"
        )
        self.rules = self.root / "rules.json"
        self.rules.write_text(json.dumps([
            {"rule_id": "seed", "head": ["?x", "<urn:reach>", "?y"],
             "body": [["?x", "<urn:edge>", "?y"]]},
            {"rule_id": "walk", "head": ["?x", "<urn:reach>", "?z"],
             "body": [["?x", "<urn:reach>", "?y"], ["?y", "<urn:edge>", "?z"]]},
        ]))
        self.pack = self.root / "graph.pack"
        self.build_args = ["build", "--sources", self.data, "--profile", "datalog-v1",
                           "--rules", self.rules, "--pack", self.pack]
        self.query = self.root / "query.rq"
        # Property paths and ORDER BY exercise the classic SPARQL engine.
        self.query.write_text("SELECT ?o WHERE { <urn:a> <urn:edge>+ ?o } ORDER BY ?o")
        self.shapes = self.root / "shapes.ttl"
        self.shapes.write_text(
            "@prefix sh: <http://www.w3.org/ns/shacl#> . "
            "<urn:shape> a sh:NodeShape; sh:targetNode <urn:c>; "
            "sh:property [ sh:path <urn:edge>; sh:minCount 1 ] ."
        )

    def command(self, args, *, binary=BINARY, timeout=5000, address=2**31, output=65536, rss=None):
        argv = [sys.executable, ADAPTER, "--binary", binary, "--timeout-ms", str(timeout),
                "--max-address-space-bytes", str(address), "--max-output-bytes", str(output)]
        if rss is not None:
            argv += ["--max-rss-bytes", str(rss)]
        return [*argv, "--", *args]

    def read_receipt(self, stderr):
        return json.loads(stderr.splitlines()[-1])["process_budget"]

    def run_cli(self, args, expected=None, **options):
        result = subprocess.run(self.command(args, **options), capture_output=True, timeout=12)
        report = self.read_receipt(result.stderr)
        self.assertEqual(report["reason"], expected, result.stderr)
        self.assertEqual(result.returncode, 0 if expected is None else 2)
        self.assertGreater(report["peak_rss_bytes"], 0)
        self.assertEqual(report["output_bytes"], len(result.stdout))
        if expected is not None:
            self.assertEqual(result.stdout, b"")
        return report, json.loads(result.stdout) if result.stdout else None

    def test_build_query_and_shacl(self):
        report, receipt = self.run_cli(self.build_args)
        self.assertTrue(report["pack_replaced"])
        self.assertEqual(receipt["pack"], str(self.pack))
        self.assertEqual((receipt["explicit_facts"], receipt["inferred_facts"]), (2, 3))
        self.assertTrue(receipt["fixpoint_reached"])
        baseline = self.pack.read_bytes()
        args = ["query", "--pack", self.pack, "--query", self.query]
        report, result = self.run_cli(args)
        self.assertEqual(result["results"]["bindings"], [
            {"o": {"type": "uri", "value": "urn:b"}},
            {"o": {"type": "uri", "value": "urn:c"}},
        ])
        self.run_cli(args, output=report["output_bytes"])
        self.run_cli(args, "output_bytes", output=report["output_bytes"] - 1)
        self.run_cli(args, "child_failed", address=1024 * 1024)
        self.run_cli(args, "rss_bytes", rss=4096)
        partial = subprocess.run(
            self.command([*args, "--max-rows", "1", "--allow-truncation"]),
            capture_output=True, timeout=12,
        )
        self.assertEqual((partial.returncode, partial.stdout), (2, b""))
        self.assertEqual(self.read_receipt(partial.stderr)["reason"], "adapter_failed")
        validate = ["validate", "--pack", self.pack, "--shapes", self.shapes]
        _, validation = self.run_cli(validate)
        self.assertFalse(validation["report"]["conforms"])
        self.assertEqual(validation["report"]["target_count"], 1)
        self.assertEqual([v["focus_term"] for v in validation["report"]["violations"]], ["<urn:c>"])
        self.run_cli(validate, "output_bytes", output=8)
        # The new input would produce different bytes if accidentally published.
        (self.data / "graph.ttl").write_text("<urn:new> <urn:edge> <urn:input> .\n")
        self.run_cli(self.build_args, "output_bytes", output=8)
        self.run_cli(self.build_args, "rss_bytes", rss=4096)
        self.run_cli(self.build_args, "child_failed", address=1024 * 1024)
        # Reading rules from a pipe without a writer blocks CLI preparation.
        self.rules.unlink()
        os.mkfifo(self.rules)
        report, _ = self.run_cli(self.build_args, "deadline", timeout=500)
        self.assertIsNotNone(report["stop_to_reap_ms"])
        self.assertEqual(self.pack.read_bytes(), baseline)
        self.assertEqual(list(self.root.glob(".ontokiln-budget-*")), [])

    def test_deadline_and_cancel_discard_output(self):
        ready = self.root / "ready"
        executable = self.root / "slow"
        executable.write_text(
            "#!/bin/sh\nprintf 'partial'\ntouch \"$3\"\nexec sleep 30\n"
        )
        executable.chmod(0o700)
        args = ["query", "--query", ready]
        report, _ = self.run_cli(args, "deadline", binary=executable, timeout=200)
        self.assertIsNotNone(report["stop_to_reap_ms"])
        ready.unlink()
        with subprocess.Popen(self.command(args, binary=executable),
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE) as proc:
            try:
                until = time.monotonic() + 4
                while not ready.exists() and proc.poll() is None and time.monotonic() < until:
                    time.sleep(0.01)
                self.assertTrue(ready.exists())
                os.kill(proc.pid, signal.SIGTERM)
                output, diagnostic = proc.communicate(timeout=5)
            finally:
                if proc.poll() is None:
                    proc.kill()
                    proc.wait()
        report = self.read_receipt(diagnostic)
        self.assertEqual((proc.returncode, output, report["reason"]), (2, b"", "cancelled"))
        self.assertIsNotNone(report["cancel_to_reap_ms"])
        print(f"Measured cancel-to-reap {report['cancel_to_reap_ms']:.2f} ms")


if __name__ == "__main__":
    unittest.main()
