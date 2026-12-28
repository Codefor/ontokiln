#!/usr/bin/env python3
"""Reject well-typed changes to the Lean models using independent expectations."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

import core_obligations as obligations
import spec_matrix


# Reference controls must see their own mutated module. Compile only the
# required independent imports with the same Lean, outside the Lake cache.
RDF = "crates/pack/src/v4/Rdf"
RULES = "crates/compiler/src/v4_materialize/RdfRules"
ALGEBRA = "crates/reasoner/src/v4/Algebra"
PATH = "src/shacl/RdfPath"
REFERENCE_IMPORTS = {
    "src/query/Mixed": [RDF, ALGEBRA, "src/query/Derived", "src/query/Construct",
                        "src/query/ConstructRead", "src/query/ConstructScope"],
    RDF + "Identity": [RDF, RDF + "Image", RDF + "Wire"],
    "crates/compiler/src/v4_materialize/Datalog": [RDF, RULES],
    ALGEBRA: [RDF],
    "crates/reasoner/src/v4/Probes": [RDF, ALGEBRA],
    "src/query/Derived": [RDF, ALGEBRA],
    "src/query/Construct": [RDF, ALGEBRA, "src/query/Derived"],
    "src/query/ConstructRead": [RDF, ALGEBRA, "src/query/Derived", "src/query/Construct"],
    "src/query/ConstructScope": [RDF, ALGEBRA, "src/query/Derived", "src/query/Construct",
                                "src/query/ConstructRead"],
    "src/query/ConstructChain": [RDF, ALGEBRA, "src/query/Derived", "src/query/Construct",
                                "src/query/ConstructRead", "src/query/ConstructScope"],
    PATH: [RDF, RULES],
    "src/shacl/RdfNested": [RDF, RULES, PATH, ALGEBRA, "src/shacl/RdfValidation", "src/shacl/budget"],
    "src/shacl/RdfComposed": [RDF, RULES, PATH, ALGEBRA, "src/shacl/RdfValidation",
                              "src/shacl/budget", "src/shacl/RdfNested"],
    "src/shacl/RdfValidation": [RDF, RULES, PATH, ALGEBRA],
    "crates/pack/src/v4/RdfWire": [RDF, RDF + "Image"],
    "crates/pack/src/v4/ValidationBudget": [RDF],
    "crates/pack/src/v4/StreamWire": ["crates/pack/src/v4/body"],
    "src/artifact/StreamBinding": ["src/artifact/binding"],
}


def prepare_imports(lean, root, cases):
    # Compile the clean prerequisites once per run. Each control gets links
    # to its declared imports only, never to the model it will overwrite.
    for model in sorted({case.model for case in cases}):
        for name in REFERENCE_IMPORTS.get(model, ()):
            if name == model:
                raise ValueError(f"Control imports its own model: {model}")
            output = root / (name + ".olean")
            if not output.exists():
                output.parent.mkdir(parents=True, exist_ok=True)
                subprocess.run([lean, "-o", output, name + ".lean"],
                               env=dict(os.environ, LEAN_PATH=str(root)), check=True)


def check(lean, case, deps, mutated, imports):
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
        if case.model in REFERENCE_IMPORTS:
            for name in REFERENCE_IMPORTS[case.model]:
                output = root / (name + ".olean")
                output.parent.mkdir(parents=True, exist_ok=True)
                output.symlink_to(imports / (name + ".olean"))
        elif case.model.startswith("crates/pack/") or case.model.endswith("CandidatesProof"):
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
    with TemporaryDirectory() as tmp:
        imports = Path(tmp).resolve()
        prepare_imports(lean, imports, cases)

        def verify(case):
            check(lean, case, deps, False, imports)
            check(lean, case, deps, True, imports)
            return case

        # Every pair retains its own positive and negative compilation.
        # Bound concurrency on small CI runners and report in registry order.
        with ThreadPoolExecutor(max_workers=min(4, os.cpu_count() or 1)) as pool:
            for case in pool.map(verify, cases):
                print(f"Rejected spec change in {case.key} at {case.witness}: "
                      f"{case.old!r} -> {case.new!r}", flush=True)
    summary = (f"Independent model checks for {len(ids)} contracts rejected "
               f"{len(cases)} compiling specification changes.")
    print(summary)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            print(f"\n{summary}\n", file=f)


if __name__ == "__main__":
    main()
