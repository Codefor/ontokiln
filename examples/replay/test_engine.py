"""Request an engine witness, then pass its exact bytes to the separate Lean CLI."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
P = "urn:link"
G = "urn:named"


def edge(x, y, graph=None):
    return [graph, "urn:" + x, P, "urn:" + y]


class EngineReplay(unittest.TestCase):
    binary = HERE.parents[1] / "target" / "debug" / "examples" / "derive"
    direct = False

    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.ctx, self.goal = root / "context.json", root / "target.json"
        self.proof, self.pack = root / "certificate.json", root / "snapshot.pack"

    def trusted(self, rows, graph=None, predicate=P):
        self.ctx.write_text(json.dumps({
            "profile": "transitive-iri-v1", "graph": graph, "predicate": predicate, "sources": rows,
        }))

    def verify(self, expected="accepted", *, limit=None):
        cmd = [sys.executable, HERE / "check.py", self.ctx, self.goal, self.proof]
        if limit is not None:
            cmd.extend(["--limit", str(limit)])
        if self.direct:
            cmd.append("--direct")
        result = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        self.assertEqual((result.stdout.strip(), result.returncode),
                         (expected, 0 if expected == "accepted" else 1), result.stderr)

    def derive(self, goal, *flags, limit=None, failure=None):
        self.goal.write_text(json.dumps(goal))
        if limit is not None:
            flags = (*flags, "--limit", str(limit))
        result = subprocess.run([self.binary, self.ctx, self.goal, *flags],
                                capture_output=True, timeout=60)
        if failure:
            self.assertNotEqual(result.returncode, 0)
            self.assertEqual(result.stdout, b"")
            self.assertTrue(result.stderr.startswith(failure.encode()), result.stderr)
            return
        self.assertEqual(result.returncode, 0, result.stderr)
        self.proof.write_bytes(result.stdout)
        self.verify(limit=limit)
        cert = json.loads(result.stdout)
        self.assertEqual(cert["steps"][-1]["fact"], goal)
        return cert

    def test_request_other_goals_after_reload(self):
        # The input order differs from path order. D1 contributes two edges.
        rows = [["D1", edge("c", "d")], ["D1", edge("a", "b")], ["D2", edge("b", "c")]]
        self.trusted(rows + [["other", edge("a", "d", G)]])
        goal = edge("a", "d")
        cert = self.derive(goal, "--save-pack", self.pack, limit=5)
        steps = cert["steps"]
        self.assertEqual(len(steps), 5)
        self.assertCountEqual([[s["document"], s["fact"]] for s in steps if "document" in s], rows)
        for i, step in enumerate(steps):
            if "rule" in step:
                left, right = step["refs"]
                self.assertTrue(0 <= left < i and 0 <= right < i)
                a, b = steps[left]["fact"], steps[right]["fact"]
                self.assertEqual(a[3], b[1])
                self.assertEqual(dict(step["bindings"]), {"x": a[1], "y": a[3], "z": b[3]})
                self.assertEqual(step["fact"], [None, a[1], P, b[3]])

        saved = self.pack.read_bytes()
        reload = ("--load-pack", self.pack)
        self.derive(goal, *reload, limit=4, failure="exhausted")
        self.derive(edge("b", "d"), *reload, limit=3)
        direct = self.derive(edge("a", "d", G), *reload, limit=1)
        self.assertEqual(direct["steps"][0]["document"], "other")
        self.assertEqual(self.pack.read_bytes(), saved)

    def test_long_chain_budget_boundaries(self):
        self.trusted([["D", edge(str(i), str(i + 1))] for i in range(129)])
        short = self.derive(edge("0", "32"), "--save-pack", self.pack)
        self.assertEqual(len(short["steps"]), 63)
        reload = ("--load-pack", self.pack)
        self.derive(edge("0", "33"), *reload, failure="exhausted")
        long = self.derive(edge("0", "128"), *reload, limit=256)
        self.assertEqual(len(long["steps"]), 255)
        self.derive(edge("0", "129"), *reload, limit=256, failure="exhausted")

    def test_publish_only_verified_bytes(self):
        self.trusted([["D1", edge("a", "b")], ["D2", edge("b", "c")]])
        expected = self.derive(edge("a", "c"), "--save-pack", self.pack)
        cmd = [sys.executable, HERE / "prove.py", self.ctx, self.goal]
        if self.direct:
            cmd.append("--direct")
        for flags in ([], ["--load-pack", self.pack]):
            result = subprocess.run([*cmd, "--binary", self.binary, *flags],
                                    capture_output=True, timeout=60)
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout), expected)
            self.assertEqual(result.stderr.strip(), b"accepted")

        # A successful producer exit with an invalid binding must not publish.
        expected["steps"][-1]["bindings"][1][1] = "urn:a"
        bad = self.ctx.parent / "bad-producer"
        bad.write_text("#!/usr/bin/env python3\nprint(" + repr(json.dumps(expected)) + ")\n")
        bad.chmod(0o700)
        result = subprocess.run([*cmd, "--binary", bad], capture_output=True, timeout=60)
        self.assertEqual((result.returncode, result.stdout, result.stderr.strip()),
                         (1, b"", b"invalid"))

        # Even a valid proof of a substituted goal must fail. The generator
        # is given its own copy, never the verifier's authoritative request.
        other = {"sha256": expected["sha256"], "steps": expected["steps"][:1]}
        bad.write_text("#!/usr/bin/env python3\nimport sys, pathlib\n"
                       "pathlib.Path(sys.argv[2]).write_text(" + repr(json.dumps(edge("a", "b"))) + ")\n"
                       "print(" + repr(json.dumps(other)) + ")\n")
        result = subprocess.run([*cmd, "--binary", bad], capture_output=True, timeout=60)
        self.assertEqual((result.returncode, result.stdout, result.stderr.strip()),
                         (1, b"", b"invalid"))
        self.assertEqual(json.loads(self.goal.read_bytes()), edge("a", "c"))

        bad.write_text("#!/usr/bin/env python3\nprint('x' * 65537)\n")
        result = subprocess.run([*cmd, "--binary", bad], capture_output=True, timeout=60)
        self.assertEqual((result.returncode, result.stdout, result.stderr.strip()),
                         (3, b"", b"exhausted"))

    def test_physical_graph_and_cycles(self):
        rows = [["D1", edge("a", "b", G)], ["D2", edge("b", "c")]]
        self.trusted(rows)
        self.derive(edge("a", "c"), failure="not-found")
        self.trusted(rows, G)
        self.derive(edge("a", "c", G), failure="not-found")
        self.trusted(rows + [["D3", edge("b", "c", G)]], G)
        self.derive(edge("a", "c", G))
        self.derive(edge("a", "a", G), failure="not-found")
        self.trusted([["D1", edge("a", "b")], ["D2", edge("b", "a")]])
        self.derive(edge("a", "a"))

    def test_generation_requires_the_same_context_shape_as_replay(self):
        leaf = edge("a", "b")
        self.trusted([["D1", leaf]])
        ctx = json.loads(self.ctx.read_bytes())
        # A positional struct can deserialize in Rust, but Lean requires named fields.
        self.ctx.write_text(json.dumps(list(ctx.values())))
        self.derive(leaf, failure="invalid")
        del ctx["graph"]
        self.ctx.write_text(json.dumps(ctx))
        self.derive(leaf, failure="invalid")
        self.trusted([["D1", leaf]], predicate="https://example.org/p")
        self.derive(leaf, failure="unsupported")

    def test_save_leaves_no_partial_pack_and_preserves_existing_files(self):
        leaf = edge("a", "b")
        self.trusted([["D1", leaf]])
        self.derive(leaf, "--save-pack", self.pack, limit=0, failure="exhausted")
        self.assertFalse(self.pack.exists())
        original = b"existing destination"
        self.pack.write_bytes(original)
        self.derive(leaf, "--save-pack", self.pack, failure="error")
        self.assertEqual(self.pack.read_bytes(), original)
        if sys.platform != "win32":
            link = self.pack.with_name("dangling")
            link.symlink_to("missing")
            self.derive(leaf, "--save-pack", link, failure="error")
            self.assertTrue(link.is_symlink())
            self.assertFalse(link.exists())

    def test_pack_binds_document_identity_and_rule(self):
        # A direct leaf survives both changes. Its presence cannot authorize this Pack.
        leaf = edge("a", "b")
        self.trusted([["D1", leaf]])
        self.derive(leaf, "--save-pack", self.pack)
        self.trusted([["D2", leaf]])
        self.derive(leaf, "--load-pack", self.pack, failure="error")
        self.trusted([["D1", leaf]], predicate="urn:other")
        self.derive(leaf, "--load-pack", self.pack, failure="error")

    def test_reject_tampered_engine_witness(self):
        self.trusted([["D1", edge("a", "b")], ["D2", edge("b", "c")]])
        target = edge("a", "c")
        self.derive(target)
        original = self.proof.read_bytes()
        for change in ("inferred-as-leaf", "source", "binding", "reversed", "self-reference"):
            with self.subTest(change=change):
                cert = json.loads(original)
                steps = cert["steps"]
                if change == "inferred-as-leaf":
                    cert["steps"] = [{"document": "D1", "fact": target}]
                elif change == "source":
                    steps[0]["document"] = "D1" if steps[0]["document"] == "D2" else "D2"
                elif change == "binding":
                    steps[-1]["bindings"] = [[k, "urn:c" if k == "y" else v]
                                              for k, v in steps[-1]["bindings"]]
                elif change == "reversed":
                    steps[-1]["refs"].reverse()
                else:
                    steps[-1]["refs"][0] = len(steps) - 1
                self.proof.write_text(json.dumps(cert))
                self.verify("invalid")
        self.proof.write_bytes(original)
        self.ctx.write_bytes(self.ctx.read_bytes() + b"\n")
        self.verify("invalid")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--direct", action="store_true")
    args, rest = parser.parse_known_args()
    EngineReplay.binary = args.binary.resolve()
    EngineReplay.direct = args.direct
    unittest.main(argv=[sys.argv[0], *rest])
