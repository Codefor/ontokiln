"""Independent, named specifications. Preserve controls by identity, not just count."""
import json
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
    for c in cases:
        c.source()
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


def validate_rust(source, previous=""):
    entries = rust_controls(source)
    for name, (owner, _, _) in rust_controls(previous).items():
        if name not in entries or entries[name][0] != owner:
            raise ValueError(f"Removed or reassigned Rust control {name}")
    for name, (owner, old, new) in entries.items():
        if not old or old == new or Path(owner).read_text().count(old) != 1:
            raise ValueError(f"Check Rust mutation site for {name}")
    return entries
