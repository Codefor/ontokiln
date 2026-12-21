"""Real scenario reports against independent answer keys, including negative controls."""
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
ENGINE = ROOT / "target/debug/ontokiln"
CHECK = ROOT / ".lake/build/bin/ontokiln-check-scenario"
K = "<urn:k>"
LTR, RTL = '"text"@en--ltr', '"text"@en--rtl'


def request(query, domains):
    return {"program": {"input_predicate": "<urn:input>", "query": query, "domains": domains}}


def key(variables, entries):
    return {"vars": variables, "answers": [
        {"requires": world, "answer": answer} for world, answer in entries
    ]}


class ScenarioContract(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name)
        self.req, self.expected, self.raw, pack = [
            root / name for name in ("request.json", "key.json", "report.json", "test.pack")
        ]
        subprocess.check_output([ENGINE, "build", "--sources", HERE / "ontology", "--pack", pack])
        self.command = [ENGINE, "query", "--pack", pack, "--scenario", self.req]

    def verify(self, code, data=None, *, summary=False):
        if data is not None:
            self.raw.write_text(json.dumps(data))
        key_arg = "--summary" if summary else self.expected
        result = subprocess.run([CHECK, self.req, key_arg, self.raw],
                                capture_output=True, text=True, timeout=15)
        self.assertEqual(result.returncode, code, result.stderr + result.stdout)
        if code in (0, 1):
            label = "summary-consistent" if summary else "accepted"
            self.assertEqual(result.stdout.strip(), (label, "invalid")[code])

    def evaluate(self, program, expected):
        self.req.write_text(json.dumps(program))
        self.expected.write_text(json.dumps(expected))
        self.raw.write_bytes(subprocess.check_output(self.command))
        self.verify(0)  # Original bytes, before Python parses the report.
        self.verify(0, summary=True)
        return json.loads(self.raw.read_bytes())

    def test_finite(self):
        expected = json.loads((HERE / "finite.expected.json").read_text())
        out = self.evaluate(json.loads((HERE / "finite.json").read_text()), expected)
        # The summary cannot omit a row, add a duplicate, use loose bounds,
        # relabel a possibility, or hide or invent an input's influence.
        for field, change in [
            ("rows", lambda rows: rows.pop()),
            ("rows", lambda rows: rows.append(rows[0])),
            ("rows", lambda rows: rows[0].update(max=2)),
            ("rows", lambda rows: rows[0].update(status="certain")),
            ("unknown", lambda keys: keys.append("<urn:color>")),
            ("affects_results", lambda keys: keys.pop()),
            ("affects_results", lambda keys: keys.append("<urn:color>")),
        ]:
            altered = copy.deepcopy(out)
            change(altered["summary"][field])
            self.verify(1, altered)

        east = {"branch": {"type": "uri", "value": "urn:east"}}
        index = {(a["requires"]["<urn:region>"], a["requires"]["<urn:tier>"]): i
                 for i, a in enumerate(out["alternatives"])}
        yes = index["<urn:east>", '"plus"']
        tier = index["<urn:east>", '"basic"']
        both = index["<urn:west>", '"basic"']
        for pair in ([tier, yes], [yes, both], [yes, yes], [yes, 99], None):
            # Respectively change tier, both, neither, use a bad index, omit.
            altered = copy.deepcopy(out)
            claim = next(c for c in altered["summary"]["rows"] if c["row"] == east)
            if pair is None:
                del claim["witnesses"]["<urn:region>"]
            else:
                claim["witnesses"]["<urn:region>"] = pair
            self.verify(1, altered)
        # Other valid evidence must work, even in reverse order.
        claim = next(c for c in out["summary"]["rows"] if c["row"] == east)
        claim["witnesses"]["<urn:region>"] = [index["<urn:north>", '"plus"'], yes]
        self.verify(0, out)

    def test_counts_and_irrelevant_input(self):
        program = request('SELECT ?v WHERE { { VALUES ?v { <urn:x> } } UNION '
                          '{ <urn:k> <urn:input> <urn:b> . BIND(<urn:x> AS ?v) } }',
                          {K: ["<urn:a>", "<urn:b>"], "<urn:z>": [LTR, RTL]})
        x = {"v": {"type": "uri", "value": "urn:x"}}
        expected = key(["v"], [({K: value, "<urn:z>": z}, rows)
                               for value, rows in (("<urn:a>", [x]), ("<urn:b>", [x, x]))
                               for z in (LTR, RTL)])
        out = self.evaluate(program, expected)
        self.assertEqual(out["summary"]["affects_results"], [K])
        altered = copy.deepcopy(out)
        altered["summary"]["rows"][0]["witnesses"] = {}
        self.verify(1, altered)
        double = next(a for a in out["alternatives"] if a["requires"][K] == "<urn:b>")
        double["answer"]["results"]["bindings"].pop()
        self.verify(1, out)

    def test_direction(self):
        program = request("SELECT ?v WHERE { <urn:k> <urn:input> ?v }", {K: [LTR, RTL]})
        expected = key(["v"], [({K: term}, [{"v": {"type": "literal", "value": "text",
                                 "xml:lang": "en", "its:dir": direction}}])
                               for term, direction in [(LTR, "ltr"), (RTL, "rtl")]])
        out = self.evaluate(program, expected)
        del out["alternatives"][0]["answer"]["results"]["bindings"][0]["v"]["its:dir"]
        self.verify(1, out)

    def test_ask(self):
        for query, left, right in [
            ("ASK { VALUES (?__s ?__p ?__o) {} }", False, False),
            ("ASK { <urn:k> <urn:input> ?v }", True, True),
            ('ASK { <urn:k> <urn:input> "text"@en--ltr }', True, False),
        ]:
            expected = key(None, [({K: LTR}, left), ({K: RTL}, right)])
            out = self.evaluate(request(query, {K: [LTR, RTL]}), expected)
            for verdict in ("unknown", "certain_true", "certain_false"):
                if verdict != out["summary"]["ask"]:
                    self.verify(1, dict(out, summary=dict(out["summary"], ask=verdict)))
        # A different policy produces a consistent report that passes native
        # replay, yet contradicts the independent mixed ASK answer key.
        self.expected.write_text(json.dumps(key(None, [({K: LTR}, True), ({K: RTL}, False)])))
        self.req.write_text(json.dumps(request("ASK {}", {K: [LTR, RTL]})))
        self.raw.write_bytes(subprocess.check_output(self.command))
        subprocess.check_output([*self.command, "--verify-scenario", self.raw])
        self.verify(0, summary=True)
        self.verify(1)

    def test_pinned_version_and_binding_shape(self):
        program = request("SELECT ?v WHERE { <urn:k> <urn:input> ?v }", {K: ["<urn:a>"]})
        row = {"v": {"type": "uri", "value": "urn:a"}}
        out = self.evaluate(program, key(["v"], [({K: "<urn:a>"}, [row])]))
        for summary in (False, True):
            for pin, code in [(None, 0), (out["version"], 0), ("0" * 64, 1), ("bad", 2)]:
                self.req.write_text(json.dumps(dict(program, expect_version=pin)))
                self.verify(code, out, summary=summary)
            self.req.write_text(json.dumps(program))
            for k in ("version", "semantic_fingerprint", "request_sha256", "view"):
                bad = copy.deepcopy(out)
                del bad[k]
                self.verify(2, bad, summary=summary)
            for malformed in ({"extra": row["v"]}, {"v": 1}, {"v": {"type": "uri"}},
                              {"v": dict(row["v"], datatype="urn:bad")},
                              {"v": {"type": "literal", "value": "x", "its:dir": "rtl"}}):
                bad = copy.deepcopy(out)
                bad["alternatives"][0]["answer"]["results"]["bindings"] = [malformed]
                bad["summary"]["rows"][0]["row"] = malformed
                self.verify(2, bad, summary=summary)
        bad = copy.deepcopy(out)
        bad["alternatives"][0]["answer"]["head"]["vars"] = ["v", "v"]
        self.verify(2, bad, summary=True)

    def test_unbound_projected_variable(self):
        program = request("SELECT ?v WHERE { OPTIONAL { <urn:k> <urn:none> ?v } }", {})
        self.evaluate(program, key(["v"], [({}, [{}])]))

    def test_wire_boundary(self):
        program = request("SELECT ?v WHERE { <urn:k> <urn:input> ?v }", {K: ["<urn:a>"]})
        row = {"v": {"type": "uri", "value": "urn:a"}}
        out = self.evaluate(program, key(["v"], [({K: "<urn:a>"}, [row])]))
        for change in ({"status": "maybe"}, {"witnesses": {K: [0]}}, {"min": -1}):
            bad = copy.deepcopy(out)
            bad["summary"]["rows"][0].update(change)
            self.verify(2, bad)
        for change in ({"boolean": True}, {"head": {"vars": ["other"]}}):
            bad = copy.deepcopy(out)
            bad["alternatives"][0]["answer"].update(change)
            self.verify(2, bad)
        for domain in ([], [LTR, LTR], [f"<urn:x{i}>" for i in range(33)]):
            program["program"]["domains"][K] = domain
            self.req.write_text(json.dumps(program))
            self.verify(2, out)

    def test_false_certainty_in_rust(self):
        # Change only Rust in a disposable checkout. No reliance on a parser
        # failure, stale digest, or differences between the two executions.
        root = self.req.parent
        for folder in ("src", "crates", "contracts", "vendor"):
            shutil.copytree(ROOT / folder, root / folder)
        for name in ("Cargo.toml", "Cargo.lock", "build.rs", "rust-toolchain.toml"):
            shutil.copyfile(ROOT / name, root / name)
        source = root / "src/scenario.rs"
        original = source.read_text()
        self.assertEqual(original.count("else if n == bags.len() {"), 1)
        source.write_text(original.replace("else if n == bags.len() {", "else if n > 0 {"))
        env = os.environ.copy()
        if not env.get("ONTOKILN_BUILD_REVISION"):
            env["ONTOKILN_BUILD_REVISION"] = subprocess.check_output(
                ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
        env["CARGO_PROFILE_DEV_DEBUG"] = "0"
        subprocess.run(["cargo", "build", "--quiet", "--locked", "--offline", "--bin",
                        "ontokiln", "--target-dir", "target"], cwd=root, env=env, check=True)
        query = 'ASK { <urn:k> <urn:input> "text"@en--ltr }'
        expected = key(None, [({K: LTR}, True), ({K: RTL}, False)])
        self.evaluate(request(query, {K: [LTR, RTL]}), expected)
        mutant = [root / "target/debug/ontokiln", *self.command[1:]]
        self.raw.write_bytes(subprocess.check_output(mutant))
        self.assertEqual(json.loads(self.raw.read_bytes())["summary"]["ask"], "certain_true")
        subprocess.check_output([*mutant, "--verify-scenario", self.raw])
        self.verify(1, summary=True)
        self.verify(1)

    def test_even_empty_answers_are_required(self):
        program = request("SELECT ?v WHERE { VALUES ?v {} }", {K: [LTR, RTL]})
        expected = key(["v"], [({K: LTR}, []), ({K: RTL}, [])])
        out = self.evaluate(program, expected)
        a, b = out["alternatives"]
        for alts in ([], [a], [a, a], [a, b, b]):
            self.verify(1, dict(out, alternatives=alts))
            self.verify(1, summary=True)
        self.verify(0, dict(out, alternatives=[b, a]))
        for entries in (expected["answers"][:1], expected["answers"] * 2):
            self.expected.write_text(json.dumps(dict(expected, answers=entries)))
            self.verify(1, out)
        # With no inputs there is still one legal completion, the empty map.
        self.evaluate(request("ASK {}", {}), key(None, [({}, True)]))


if __name__ == "__main__":
    unittest.main()
