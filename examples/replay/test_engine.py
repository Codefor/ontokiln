"""Request an engine witness, then pass its exact bytes to the separate Lean CLI."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest

HERE = Path(__file__).resolve().parent
P = "urn:link"
G = "urn:named"
TYPE = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
RDFS = "http://www.w3.org/2000/01/rdf-schema#"
CODES = {"accepted": 0, "invalid": 1, "unsupported": 2, "exhausted": 3,
         "not-found": 4, "error": 5}


def edge(x, y, graph=None):
    return [graph, "urn:" + x, P, "urn:" + y]


class EngineReplay(unittest.TestCase):
    binary = HERE.parents[1] / "target" / "debug" / "examples" / "derive"
    runner = []
    cli = None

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
        cmd.extend(self.runner)
        result = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
        self.assertEqual((result.stdout.strip(), result.returncode),
                         (expected, CODES[expected]), result.stderr)

    def derive(self, goal, *flags, limit=None, failure=None):
        self.goal.write_text(json.dumps(goal))
        if limit is not None:
            flags = (*flags, "--limit", str(limit))
        result = subprocess.run([self.binary, self.ctx, self.goal, *flags],
                                capture_output=True, timeout=60)
        if failure:
            self.assertEqual(result.returncode, CODES[failure], result.stderr)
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

    def test_replay_the_saved_pack_witness_against_separate_field_sources(self):
        if self.cli is None:
            self.skipTest("pass --cli to test the Pack CLI")
        sources = HERE.parent / "scenarios" / "ontology"
        rules, goal = HERE / "field-rules.json", HERE / "field-goal.json"
        subprocess.run([self.cli, "build", "--pack", self.pack, "--sources", sources,
                        "--rules", rules], check=True, capture_output=True, timeout=60)
        saved = subprocess.check_output([self.cli, "inspect", "--pack", self.pack,
                                         "--rules", rules, "--explain", goal], timeout=60)
        self.proof.write_bytes(saved)
        self.ctx.write_bytes((HERE / "field-context.json").read_bytes())
        cmd = [sys.executable, HERE / "check_pack.py", self.ctx, goal, self.proof,
               "--binary", self.cli, "--pack", self.pack, "--rules", rules, *self.runner]
        def expect(status, code):
            got = subprocess.run(cmd, capture_output=True, text=True, timeout=60)
            self.assertEqual((got.stdout.strip(), got.returncode), (status, code), got.stderr)
        expect("accepted", 0)
        # The Pack and the Rust check are still valid. Only the independent
        # context changed, so the Lean replay must reject the missing premise.
        ctx = json.loads(self.ctx.read_bytes())
        ctx["sources"].pop()
        self.ctx.write_text(json.dumps(ctx))
        expect("invalid", 1)
        forged = json.loads(saved)
        forged["proof"]["steps"][0]["sha256"] = "0" * 64
        self.proof.write_text(json.dumps(forged))
        expect("pack-check-failed", 5)

    def test_rdfs_and_custom_rule_share_one_witness(self):
        self.ctx.write_bytes((HERE / "mixed-context.json").read_bytes())
        goal = json.loads((HERE / "mixed-target.json").read_bytes())
        self.assertEqual(goal, [None, "urn:sensor", TYPE, "urn:ActiveAsset"])
        cert = self.derive(goal, "--save-pack", self.pack)
        steps = cert["steps"]
        required = {"rdfs-v1:property", "rdfs-v1:domain", "rdfs-v1:type", "mark-active"}
        self.assertTrue(required <= {s.get("rule") for s in steps})
        self.assertEqual(steps[-1]["rule"], "mark-active")
        reload = ("--load-pack", self.pack)
        self.derive(goal, *reload, limit=1, failure="exhausted")
        self.verify("exhausted", limit=1)

        # Reversing two true premises still violates the ordered rule body.
        steps[-1]["refs"].reverse()
        self.proof.write_text(json.dumps(cert))
        self.verify("invalid")
        steps[-1]["refs"].reverse()

        # Keep the id and head, change one condition and recompute the digest.
        # Both the old proof and a reload for an unchanged leaf must fail.
        ctx = json.loads(self.ctx.read_bytes())
        ctx["rules"][0]["body"][1][2] = "urn:inactive"
        self.ctx.write_text(json.dumps(ctx))
        cert["sha256"] = hashlib.sha256(self.ctx.read_bytes()).hexdigest()
        self.proof.write_text(json.dumps(cert))
        self.verify("invalid")
        self.derive(ctx["sources"][0][1], *reload, failure="error")
        self.derive(goal, failure="not-found")

    def test_builtin_rdfs_uses_only_the_physical_default_graph(self):
        sc, sp = RDFS + "subClassOf", RDFS + "subPropertyOf"
        triples = [
            ["urn:A", sc, "urn:B"], ["urn:B", sc, "urn:C"],
            [P, sp, "urn:q"], ["urn:q", sp, "urn:r"],
            [P, RDFS + "range", "urn:A"], ["urn:x", P, "urn:y"],
        ]
        rows = [["S", [None, *t]] for t in triples] + [["N", edge("x", "z", G)]]
        self.ctx.write_text(json.dumps({"profile": "rdfs-supported-v1", "graph": None,
                                        "rules": [], "sources": rows}))
        for atom, rule in [
            (["urn:A", sc, "urn:C"], "subclass-transitive"),
            ([P, sp, "urn:r"], "subproperty-transitive"),
            (["urn:y", TYPE, "urn:A"], "range"),
        ]:
            flag = "--load-pack" if self.pack.exists() else "--save-pack"
            cert = self.derive([None, *atom], flag, self.pack)
            self.assertEqual(cert["steps"][-1]["rule"], "rdfs-v1:" + rule)
        self.derive([None, "urn:z", TYPE, "urn:A"], "--load-pack", self.pack, failure="not-found")

    def test_named_datalog_recursion_and_repeated_variable(self):
        rules = [
            {"id": "chain", "head": ["?x", P, "?z"],
             "body": [["?x", P, "?y"], ["?y", P, "?z"]]},
            {"id": "loop", "head": ["?x", "urn:loop", "?p"], "body": [["?x", "?p", "?x"]]},
        ]
        rows = [["N", edge(x, y, G)] for x, y in ("ab", "bc", "ca")] + [["D", edge("c", "d")]]
        self.ctx.write_text(json.dumps({"profile": "datalog-iri-v1", "graph": G,
                                        "rules": rules, "sources": rows}))
        cert = self.derive([G, "urn:a", "urn:loop", P], "--save-pack", self.pack)
        last = cert["steps"][-1]
        self.assertEqual(last["rule"], "loop")
        self.assertEqual(dict(last["bindings"]), {"x": "urn:a", "p": P})
        self.assertEqual([cert["steps"][i]["fact"] for i in last["refs"]], [edge("a", "a", G)])
        self.derive(edge("a", "d", G), "--load-pack", self.pack, failure="not-found")
        self.derive(edge("a", "b", G), "--load-pack", self.pack, limit=1)

    def test_join_witness_stays_local_as_the_closure_grows(self):
        rule = {"id": "join", "head": ["?x", "urn:r", "?y"],
                "body": [["?x", "urn:p", "?z"], ["?z", "urn:q", "?y"]]}
        ctx = {"profile": "datalog-iri-v1", "graph": None, "rules": [rule]}
        goal = [None, "urn:x0", "urn:r", "urn:y0"]
        rows = [["L", [None, f"urn:x{i}", "urn:p", "urn:middle"]] for i in range(128)]
        rows += [["R", [None, "urn:middle", "urn:q", f"urn:y{i}"]] for i in range(128)]
        # Start with the only two sources needed by this goal.
        ctx["sources"] = [rows[0], rows[128]]
        self.ctx.write_text(json.dumps(ctx))
        small = self.derive(goal, limit=3)
        ctx["sources"] = rows
        self.ctx.write_text(json.dumps(ctx))
        wide = self.derive(goal, "--save-pack", self.pack, limit=3)
        self.assertNotEqual(small["sha256"], wide["sha256"])
        self.assertEqual(small["steps"], wide["steps"])
        self.assertEqual(len(wide["steps"]), 3)
        self.pack.unlink()
        self.verify(limit=3)

        # Exceeding the context budget must not return a partial certificate.
        rows.append(["R", [None, "urn:middle", "urn:q", "urn:extra"]])
        self.ctx.write_text(json.dumps(ctx))
        self.derive(goal, failure="exhausted")
        self.verify("exhausted")

    def test_two_derived_premises_reuse_the_same_leaf(self):
        forward = ["?x", "urn:forward", "?y"]
        reverse = ["?y", "urn:reverse", "?x"]
        pair = ["?x", "urn:pair", "?y"]
        rules = [
            {"id": "pair", "head": pair, "body": [forward, reverse]},
            {"id": "cycle", "head": forward, "body": [pair]},
            {"id": "forward", "head": forward, "body": [["?x", P, "?y"]]},
            {"id": "reverse", "head": reverse, "body": [["?x", P, "?y"]]},
        ]
        self.ctx.write_text(json.dumps({"profile": "datalog-iri-v1", "graph": None,
                                        "rules": rules, "sources": [["D", edge("a", "b")]]}))
        goal = [None, "urn:a", "urn:pair", "urn:b"]
        # Both branches depend on the same source. The cycle cannot justify either one.
        self.derive(goal, "--save-pack", self.pack, limit=3, failure="exhausted")
        self.assertFalse(self.pack.exists())
        steps = self.derive(goal, limit=4)["steps"]
        self.assertEqual(len(steps), 4)
        branches = [steps[i] for i in steps[-1]["refs"]]
        self.assertEqual([s["rule"] for s in branches], ["forward", "reverse"])
        self.assertEqual([s["refs"] for s in branches], [[0], [0]])

    def test_profiles_reject_bad_rules_even_for_an_explicit_goal(self):
        leaf = edge("a", "b")
        rule = {"id": "copy", "head": ["?x", "urn:q", "?y"], "body": [["?x", P, "?y"]]}
        ctx = {"profile": "datalog-iri-v1", "graph": None, "sources": [["D", leaf]]}
        for change in [
            {"rules": []},
            {"rules": [rule, rule]},
            {"rules": [dict(rule, id=str(i)) for i in range(17)]},
            {"rules": [dict(rule, head=["?fresh", P, "?y"])]},
            {"rules": [dict(rule, body=rule["body"] * 3)]},
            {"profile": "rdfs-supported-v1", "graph": G, "rules": []},
        ]:
            with self.subTest(change=change):
                self.ctx.write_text(json.dumps({**ctx, **change}))
                self.derive(leaf, failure="unsupported")
                self.proof.write_text(json.dumps({
                    "sha256": hashlib.sha256(self.ctx.read_bytes()).hexdigest(),
                    "steps": [{"document": "D", "fact": leaf}],
                }))
                self.verify("unsupported")
        self.ctx.write_text(json.dumps(dict(ctx, rules=[list(rule.values())])))
        self.derive(leaf, failure="invalid")
        self.trusted([["D", leaf]], predicate=TYPE)
        self.derive(leaf, failure="unsupported")

    def test_publish_only_verified_bytes(self):
        self.trusted([["D1", edge("a", "b")], ["D2", edge("b", "c")]])
        expected = self.derive(edge("a", "c"), "--save-pack", self.pack)
        cmd = [sys.executable, HERE / "prove.py", self.ctx, self.goal]
        cmd.extend(self.runner)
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
    parser.add_argument("--cli", type=Path)
    runner = parser.add_mutually_exclusive_group()
    runner.add_argument("--direct", action="store_true", help="use lean with an existing LEAN_PATH")
    runner.add_argument("--native", action="store_true", help="use the local lake build ontokiln-replay executable")
    args, rest = parser.parse_known_args()
    EngineReplay.binary = args.binary.resolve()
    EngineReplay.cli = args.cli
    EngineReplay.runner = ["--direct"] if args.direct else ["--native"] if args.native else []
    unittest.main(argv=[sys.argv[0], *rest])
