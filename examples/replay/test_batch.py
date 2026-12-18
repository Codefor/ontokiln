"""Exercise one Rust snapshot and one independent Lean replay per batch."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
CERT = json.loads((HERE / "certificate.json").read_bytes())
AB, BC, AC = [s["fact"] for s in CERT["steps"]]


def lines(*items):
    return b"".join((x if isinstance(x, bytes) else json.dumps(x).encode()) + b"\n" for x in items)


class Batch(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.ctx, self.goals = root / "ctx", root / "goals"
        self.proofs, self.pack = root / "proofs", root / "pack"
        self.ctx.write_bytes((HERE / "context.json").read_bytes())
        self.producer = self.binary

    def call(self, tool, *flags):
        args = [self.ctx, self.goals]
        if tool == "derive":
            cmd = [self.binary, *args]
        else:
            args.extend([self.proofs] if tool == "check" else ["--binary", self.producer])
            cmd = [sys.executable, HERE / (tool + ".py"), *args, *self.runner]
        return subprocess.run([*cmd, "--batch", *flags], capture_output=True, timeout=60)

    def rejected(self, tool, *flags):
        p = self.call(tool, *flags)
        self.assertNotEqual(p.returncode, 0)
        self.assertEqual(p.stdout, b"", p.stderr)

    def verify(self, expected, *flags):
        p = self.call("check", *flags)
        self.assertEqual(p.stdout.decode().splitlines(), expected, p.stderr)
        self.assertEqual(p.returncode, int(any(x != "accepted" for x in expected)), p.stderr)

    def prove(self, expected, *flags):
        p = self.call("prove", *flags)
        self.assertEqual(p.stderr.decode().splitlines(), expected)
        self.assertEqual(p.returncode, int(any(x != "accepted" for x in expected)))
        self.proofs.write_bytes(p.stdout)
        rows = [json.loads(line) for line in p.stdout.splitlines()]
        self.assertEqual([row is not None for row in rows], [x == "accepted" for x in expected])
        return rows

    def test_large_context_reuse_and_mixed_rules(self):
        ctx = json.loads((HERE / "mixed-context.json").read_bytes())
        goal = json.loads((HERE / "mixed-target.json").read_bytes())
        # Put the necessary premises beyond both single-request input limits.
        filler = [["D", [None, f"urn:item{i}", "urn:status", "urn:cold"]] for i in range(1400)]
        ctx["sources"] = filler + ctx["sources"]
        self.ctx.write_text(json.dumps(ctx))
        self.assertGreater(self.ctx.stat().st_size, 65536)
        self.goals.write_bytes(lines(goal, filler[0][1], goal))
        raw = self.call("derive", "--save-pack", self.pack)
        self.assertEqual(raw.returncode, 0, raw.stderr)
        saved = self.pack.read_bytes()
        rows = self.prove(["accepted"] * 3, "--load-pack", self.pack)
        self.assertEqual(self.pack.read_bytes(), saved)
        self.assertEqual(self.proofs.read_bytes(), raw.stdout)
        self.assertEqual(rows[0], rows[2])
        self.assertEqual(rows[0]["sha256"], hashlib.sha256(self.ctx.read_bytes()).hexdigest())
        self.assertEqual([len(r["steps"]) for r in rows], [9, 1, 9])
        self.assertEqual(rows[0]["steps"][-1]["rule"], "mark-active")
        original = self.ctx.read_bytes()
        ctx["sources"][0][0] = "changed"
        self.ctx.write_text(json.dumps(ctx))
        self.rejected("prove", "--load-pack", self.pack)
        self.ctx.write_bytes(original)
        self.pack.unlink()
        self.verify(["accepted"] * 3)
        self.ctx.write_bytes(original + b"\n")
        self.verify(["invalid"] * 3)

    def test_isolated_goals_and_budgets(self):
        missing = [None, "urn:C", "urn:depends", "urn:A"]
        edge = json.dumps(AB).encode().ljust(65536)
        self.goals.write_bytes(lines(edge, AC, missing, b"", b"\xff", edge + b" ",
                                     [None, "https://example.org/x", *AB[2:]], BC).rstrip(b"\n"))
        rows = self.prove(["accepted", "exhausted", "not-found", "invalid", "invalid",
                           "exhausted", "unsupported", "accepted"], "--limit", "1")
        self.assertEqual([rows[i]["steps"][0]["fact"] for i in (0, -1)], [AB, BC])
        self.goals.write_bytes(lines(AB, AC, BC))
        self.prove(["accepted", "exhausted", "accepted"], "--limit", "1")
        self.verify(["accepted", "invalid", "accepted"])

    def test_document_and_graph_belong_together(self):
        ctx = json.loads(self.ctx.read_bytes())
        named = ["urn:g", *AB[1:]]
        ctx["sources"] += [["copy", AB], ["named", named]]
        self.ctx.write_text(json.dumps(ctx))
        digest = hashlib.sha256(self.ctx.read_bytes()).hexdigest()

        def leaf(doc, quad):
            return {"sha256": digest, "steps": [{"document": doc, "fact": quad}]}

        # The derived goal is true, but it is not an explicit source.
        self.goals.write_bytes(lines(AB, AB, AB, named, AC, named))
        self.proofs.write_bytes(lines(leaf("copy", AB), leaf("D1", AB), leaf("named", AB),
                                      leaf("copy", named), leaf("D1", AC), leaf("named", named)))
        self.verify(["accepted", "accepted", "invalid", "invalid", "invalid", "accepted"])

    def test_no_reference_or_verdict_leaks_between_rows(self):
        orphan = dict(CERT, steps=CERT["steps"][-1:])
        leaf = dict(CERT, steps=CERT["steps"][:1])
        duplicate = b'{"sha256":"wrong",' + json.dumps(CERT).encode()[1:]
        self.goals.write_bytes(lines(AC, AC, AC, AC, AB, AC, AC))
        self.proofs.write_bytes(lines(CERT, orphan, duplicate, leaf, CERT, b" " * 65537, CERT))
        self.verify(["accepted", "invalid", "invalid", "invalid", "invalid", "exhausted", "accepted"])

    def test_framing_errors_never_publish_a_prefix(self):
        self.goals.write_bytes(lines(AC) * 1024)
        self.proofs.write_bytes(lines(CERT) * 1024)
        self.verify(["accepted"] * 1024)
        for n, m in [(0, 0), (1025, 1025), (2, 1), (1, 2)]:
            with self.subTest(goals=n, proofs=m):
                self.goals.write_bytes(lines(AC) * n)
                self.proofs.write_bytes(lines(CERT) * m)
                self.rejected("check")
                if n == m:
                    self.rejected("derive")
                    self.rejected("prove")

    def test_index_reuse_at_both_batch_limits(self):
        # A function-valued index builder once rebuilt the entire table per
        # leaf. Exercise the compiled path at both caps, without a timing SLA.
        if "--native" not in self.runner:
            self.skipTest("full-size source index is exercised by the native job")
        ctx = json.loads(self.ctx.read_bytes())
        ctx["sources"] = [
            ["D", [None, f"urn:item{i}", "urn:unused", "urn:other"]] for i in range(99998)
        ] + ctx["sources"]
        self.ctx.write_text(json.dumps(ctx))
        cert = dict(CERT, sha256=hashlib.sha256(self.ctx.read_bytes()).hexdigest())
        self.goals.write_bytes(lines(AC) * 1024)
        self.proofs.write_bytes(lines(cert) * 1024)
        self.verify(["accepted"] * 1024)

    def test_malformed_or_oversized_trusted_input_is_fatal(self):
        self.goals.write_bytes(lines(AC))
        ctx = self.ctx.read_bytes()
        too_many = json.loads(ctx)
        too_many["sources"] += [["D1", AB]] * 99999
        for data in (b'{"graph":null,' + ctx[1:], ctx.ljust(16 * 1024 * 1024 + 1),
                     json.dumps(too_many).encode()):
            self.ctx.write_bytes(data)
            # Even the correct byte digest cannot authorize this context.
            self.proofs.write_bytes(lines(dict(CERT, sha256=hashlib.sha256(data).hexdigest())))
            for tool in ("check", "derive", "prove"):
                with self.subTest(size=len(data), tool=tool):
                    self.rejected(tool)

    @unittest.skipIf(sys.platform == "win32", "requires executable script")
    def test_hostile_producer_cannot_replace_the_request_or_truncate_output(self):
        self.goals.write_bytes(lines(AC, AC))
        self.producer = self.ctx.parent / "producer"
        leaf = dict(CERT, steps=CERT["steps"][:1])

        def emit(data, code=0):
            self.producer.write_text(
                "#!/usr/bin/env python3\nimport sys, pathlib\n"
                "pathlib.Path(sys.argv[2]).write_bytes(" + repr(lines(AB, AC)) + ")\n"
                "sys.stdout.buffer.write(" + repr(data) + ")\n"
                "sys.exit(" + str(code) + ")\n")
            self.producer.chmod(0o700)

        emit(lines(leaf, CERT))
        self.assertEqual(self.prove(["invalid", "accepted"]), [None, CERT])
        self.assertEqual(self.goals.read_bytes(), lines(AC, AC))
        emit(lines({"error": "accepted"}, CERT))
        self.assertEqual(self.prove(["invalid", "accepted"]), [None, CERT])
        emit(lines(CERT, CERT), code=5)
        self.rejected("prove")
        emit(lines(CERT))
        self.rejected("prove")
        emit(lines(CERT, CERT, CERT))
        self.rejected("prove")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    runner = parser.add_mutually_exclusive_group()
    runner.add_argument("--direct", action="store_true")
    runner.add_argument("--native", action="store_true")
    args, rest = parser.parse_known_args()
    Batch.binary = args.binary.resolve()
    Batch.runner = ["--direct"] if args.direct else ["--native"] if args.native else []
    unittest.main(argv=[sys.argv[0], *rest])
