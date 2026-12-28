"""Independent, named specifications. Preserve controls by identity, not just count."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
from typing import NamedTuple

REGISTRY = "scripts/core-cases.tsv"


class Case(NamedTuple):
    key: str
    model: str
    oracle: str
    witness: str
    stop: str
    old: str
    new: str

    @property
    def cases(self):
        return Path(self.model).with_name(self.oracle + ".lean")

    def source(self):
        # Some models share a file with later refinement lemmas. Isolate the
        # definitions so a broken lemma cannot masquerade as a rejected case.
        source = Path(self.model + ".lean").read_text()
        if self.stop:
            stop = "\n" + self.stop
            if source.count(stop) != 1:
                raise ValueError(f"Invalid model prefix for {self.key}")
            source = source.split(stop)[0] + "\n"
        if not self.old or self.old == self.new or source.count(self.old) != 1:
            raise ValueError(f"Expected one mutation site for {self.key}: {self.old!r}")
        return source


def parse(text):
    for row in text.splitlines():
        if row and not row.startswith("#"):
            k, m, o, w, stop, old, new = row.split("\t")
            yield Case(k, m, o, w, stop, json.loads(old), json.loads(new))


def validate(text, ids, previous=""):
    cases = list(parse(text))
    keys = {c.key for c in cases}
    if keys != ids:
        raise ValueError(f"Review independent cases for {ids ^ keys}")
    if set(parse(previous)) - set(cases):
        raise ValueError("Removed independent specification control")
    if len({(c.model, c.old, c.new) for c in cases}) != len(cases):
        raise ValueError("Duplicate specification mutation")
    outputs = set()
    for c in cases:
        model = c.source().replace(c.old, c.new)
        key = Path(c.model + ".lean").resolve(), sha256(model.encode()).digest()
        if key in outputs:
            raise ValueError(f"Duplicate specification output for {c.key}")
        outputs.add(key)
        body = c.cases.read_text()
        if (f"import {c.model.replace('/', '.')}" not in body.splitlines()
                or len(re.findall(rf"^theorem {re.escape(c.witness)} ", body, re.M)) != 1
                or re.search(r"\b(sorry|admit|axiom)\b", body)):
            raise ValueError(f"Check independent witness {c.witness} in {c.cases}")
    return cases


RUST_CONTROLS = "scripts/check-lean-source-mutants.py"


def rust_controls(source):
    """Read the registry without executing the runner or losing duplicate keys."""
    import ast

    if not source:
        return {}
    tables = [n.value for n in ast.parse(source).body if isinstance(n, ast.Assign)
              and any(isinstance(t, ast.Name) and t.id == "cases" for t in n.targets)]
    if len(tables) != 1 or not isinstance(tables[0], ast.Dict):
        raise ValueError("Expected one literal Rust control table")
    table = tables[0]
    entries = ast.literal_eval(table)
    if len(table.keys) != len(entries) or len(set(entries.values())) != len(entries):
        raise ValueError("Duplicate Rust control name or change")
    return entries


# Retargeted controls retain the same rejected behavior and native test.
# Match both ends exactly so changing a historical control still requires review.
RUST_RETARGETS = {
    "api-dataset-select-columns": (
        (
            "crates/reasoner/src/v4.rs",
            'let [s, p, o] = ["s", "p", "o"].map',
            'let [s, p, o] = ["s", "o", "p"].map',
        ),
        (
            "crates/reasoner/src/v4.rs",
            'slots.iter_mut().zip(["s", "p", "o"])',
            'slots.iter_mut().zip(["s", "o", "p"])',
        ),
    ),
    "api-save-width": (
        (
            "crates/pack/src/v4.rs",
            "term_offsets.push(strings.len() as u64);",
            "term_offsets.push(term_offsets.last().unwrap() + term.chars().count() as u64);",
        ),
        (
            "crates/pack/src/v4.rs",
            "term_offsets.push(dictionary_bytes as u64);",
            "term_offsets.push(term_offsets.last().unwrap() + term.chars().count() as u64);",
        ),
    ),
    "api-dataset-register-bit": (
        (
            "crates/reasoner/src/v4.rs",
            "pack.is_asserted(row),",
            "!pack.is_asserted(row),",
        ),
        (
            "crates/reasoner/src/v4.rs",
            "for (graph, has_asserted, has_inferred) in pack.named_graphs() {",
            "for (graph, has_inferred, has_asserted) in pack.named_graphs() {",
        ),
    ),
    "api-query-local": (
        (
            "src/engine.rs",
            "crate::query::local_query(query)?;",
            "",
        ),
        (
            "src/engine.rs",
            "let admitted = crate::query::parse_local_query(query)?;",
            "let admitted = spargebra::SparqlParser::new().parse_query(query)?;",
        ),
    ),
    "api-query-view": (
        (
            "src/engine.rs",
            "self.reasoner.select_or_ask(query, view)",
            "self.reasoner.select_or_ask(query, View::Closure)",
        ),
        (
            "src/engine.rs",
            "self.reasoner.execute(&admitted, view)",
            "self.reasoner.execute(&admitted, View::Closure)",
        ),
    ),
}


def validate_rust(source, previous=""):
    entries = rust_controls(source)
    for name, approved in rust_controls(previous).items():
        if name not in entries or entries[name][0] != approved[0]:
            raise ValueError(f"Removed or reassigned Rust control {name}")
        if entries[name] != approved and RUST_RETARGETS.get(name) != (approved, entries[name]):
            raise ValueError(f"Changed approved Rust mutation {name}")
    seen = {}
    for name, (owner, old, new) in entries.items():
        path = Path(owner).resolve()
        before = path.read_text()
        if not old or old == new or before.count(old) != 1:
            raise ValueError(f"Check Rust mutation site for {name}")
        # Distinct anchors (e.g. with a trailing newline) can produce the
        # same file. Compare the exact text the isolated runner will write.
        key = path, sha256(before.replace(old, new).encode()).digest()
        if key in seen:
            raise ValueError(f"Duplicate Rust output for {seen[key]} and {name}")
        seen[key] = name
    return entries


def check_pull_failure(theorem, log, proof):
    """A removed loop can also remove its Lean equation. That is no counterexample."""
    check_failed_goal(theorem, log, proof, ("unsolved goals", "Tactic `rfl` failed"))


def check_charge_failure(log, proof):
    check_failed_goal("charge_exact", log, proof, ("unsolved goals", "omega could not prove the goal"))


def check_chain_failure(log, proof):
    # A mutation that removes every Err branch can erase the Result type
    # during extraction. That is not a failed proof about the loop.
    check_failed_goal("derive_loop", log, proof, ("unsolved goals", "Step failed"))


def check_failed_goal(theorem, log, proof, messages):
    lines = proof.read_text().splitlines()
    start, = [i for i, line in enumerate(lines, 1)
              if line.removeprefix("private ").startswith(f"theorem {theorem} ")]
    stop = next((i for i, line in enumerate(lines, 1) if i > start and
                 re.match(r"^(?:private )?(?:def|theorem|abbrev|end) ", line)), len(lines) + 1)
    errors = re.findall(rf"^{re.escape(str(proof))}:(\d+):\d+: error: (.*)$", log, re.M)
    if ("unknownIdentifier" in log or "Unknown identifier" in log or
            not any(start <= int(i) < stop and msg.startswith(messages)
                    for i, msg in errors)):
        raise ValueError(f"Expected a failed proof of {theorem} in {proof}")


def check_receipts(entries, reports, count):
    """Each CI worker must have rejected exactly its assigned Rust files."""
    if set(reports) != {f"shard_{i}" for i in range(1, count + 1)}:
        raise ValueError("Missing or extra Rust shard")
    for index in range(1, count + 1):
        key = f"shard_{index}"
        expected = []
        for name, (owner, old, new) in list(entries.items())[index - 1::count]:
            content = Path(owner).read_text().replace(old, new)
            expected.append([name, sha256(content.encode()).hexdigest()])
        if not expected or json.loads(reports[key]) != expected:
            raise ValueError(f"Review Rust execution report for {key}")


if __name__ == "__main__":
    registry = validate_rust(Path(RUST_CONTROLS).read_text())
    check_receipts(registry, json.loads(os.environ["RUST_REPORTS"]), 6)
    summary = f"Verified rejection of {len(registry)} distinct Rust mutations by name and file digest."
    print(summary)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as out:
            print(summary, file=out)
