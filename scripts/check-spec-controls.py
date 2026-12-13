#!/usr/bin/env python3
"""Reject well-typed changes to the Lean models using independent expectations."""
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import core_obligations as obligations
import spec_matrix


def check(lean, case, deps, mutated):
    source = case.source()
    if mutated:
        source = source.replace(case.old, case.new)
    cases = case.cases
    witness = case.witness
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        # Lean resolves a shared module prefix in one directory. Make imports
        # available without overwriting any trusted positive compilation.
        src = root / (case.model + ".lean")
        if case.model.startswith("crates/pack/") or case.model.endswith("CandidatesProof"):
            capture = obligations.folder("pack" if case.model.startswith("crates/pack/") else "rule")
            for f in capture.rglob("*.olean*"):
                target = root / f.relative_to(capture)
                if target.parent == src.parent and target.name.startswith(src.stem + ".olean"):
                    continue
                target.parent.mkdir(parents=True, exist_ok=True)
                target.symlink_to(f.resolve())
        src.parent.mkdir(parents=True, exist_ok=True)
        src.write_text(source)
        paths = [tmp, os.environ["PACK_AENEAS_LIB"], deps]
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(paths))
        subprocess.run([lean, "-o", src.with_suffix(".olean"), src], cwd=tmp,
                       env=env, check=True)
        result = subprocess.run([lean, "-DwarningAsError=true", cases], env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if not mutated:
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
    project = os.getenv("PACK_AENEAS_PROJECT") or Path(os.environ["PACK_AENEAS_DIR"], "backends/lean")
    deps = subprocess.check_output([lean.with_name("lake"), "env", "printenv", "LEAN_PATH"],
                                   text=True, cwd=project).strip()
    ids = {line.split()[0] for line in Path("scripts/core-contracts.txt").read_text().splitlines()
           if line and not line.startswith("#")}
    cases = spec_matrix.validate(Path(spec_matrix.REGISTRY).read_text(), ids)
    for case in cases:
        check(lean, case, deps, False)
        check(lean, case, deps, True)
        print(f"Rejected spec change in {case.key} at {case.witness}: {case.old!r} -> {case.new!r}",
              flush=True)
    summary = (f"Independent model checks for {len(ids)} contracts rejected "
               f"{len(cases)} compiling specification changes.")
    print(summary)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            print(f"\n{summary}\n", file=f)


if __name__ == "__main__":
    main()
