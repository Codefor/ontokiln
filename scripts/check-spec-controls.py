#!/usr/bin/env python3
"""Reject well-typed changes to the Lean models using independent expectations."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

RULE = "crates/compiler/src/v4_materialize/rule_ir"
QUERY = "src/query/request"
SHAPES = "src/shacl/targets"

# The witness must fail at the indicated theorem, not in imports or model compilation.
CONTROLS = {
    RULE: ("RuleCases", [
        ("position_matrix", "kind = .iri ∨ kind = .blank", "kind = .iri"),
        ("state_and_order", "map (y :: ·)", "map (· ++ [y])"),
    ]),
    QUERY: ("RequestCases", [
        ("admission_matrix", "dataset = false ∧", "True ∧"),
        ("admission_matrix", "kind = .construct", "kind = .describe"),
        ("projection", '["s", "p", "o"]', '["s", "p"]'),
    ]),
    SHAPES: ("TargetCases", [
        ("candidates", '"targetNode", ', ""),
        ("candidates", '"targetObjectsOf", ', ""),
        ("candidates", '"targetSubjectsOf", ', ""),
        ("candidates", '"targetClass", ', ""),
        ("candidates", ', "target"]', ']'),
        ("candidates", '"PropertyShape"]', '"PropertyShape", "Class"]'),
    ]),
}


def check(lean, model, cases, source, witness=None):
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        src = root / (model + ".lean")
        src.parent.mkdir(parents=True)
        src.write_text(source)
        env = dict(os.environ, LEAN_PATH=tmp)
        subprocess.run([lean, "-o", src.with_suffix(".olean"), src], cwd=tmp,
                       env=env, check=True)
        result = subprocess.run([lean, "-DwarningAsError=true", cases], env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if not witness:
        if result.returncode:
            raise RuntimeError(result.stdout)
        return
    lines = cases.read_text().splitlines()
    first = next(i for i, line in enumerate(lines, 1) if line.startswith(f"theorem {witness} "))
    last = next((i for i, line in enumerate(lines, 1)
                 if i > first and line.startswith(("theorem ", "end "))), len(lines) + 1)
    errors = re.findall(rf"{re.escape(cases.name)}:(\d+):\d+: error", result.stdout)
    if result.returncode != 1 or not any(first <= int(i) < last for i in errors):
        raise ValueError(f"Expected a failed proof of {witness} in {cases}\n{result.stdout}")


def main():
    lean = Path(os.environ["PACK_LEAN_BIN"]).resolve() / "lean"
    passed = 0
    for model, (oracle, mutations) in CONTROLS.items():
        source = Path(model + ".lean").read_text()
        cases = Path(model).with_name(oracle + ".lean")
        check(lean, model, cases, source)
        for witness, old, new in mutations:
            if source.count(old) != 1:
                raise ValueError(f"Expected exactly one mutation site for {old} in {model}")
            check(lean, model, cases, source.replace(old, new), witness)
            passed += 1
            print(f"Rejected spec change in {model} at {witness}: {old!r} -> {new!r}", flush=True)
    summary = f"Independent model checks rejected {passed} compiling specification changes."
    print(summary)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            print(f"\n{summary}\n", file=f)


if __name__ == "__main__":
    main()
