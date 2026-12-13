#!/usr/bin/env python3
"""Check the behavior inventory and, on the positive CI shard, Lean outputs."""
import argparse
import os
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = "scripts/core-contracts.txt"
MINIMUM = {f"{k}{i}" for k, n in dict(C=4, M=7, P=9, Q=4, E=2, S=4).items()
           for i in range(1, n + 1)}
# These are not extra proofs. Changes here still trigger the production jobs.
BOUNDARIES = {
    "src/main.rs", "src/identity.rs", "src/lib.rs",  # CLI and entry points
    "crates/compiler/src/lib.rs", "crates/pack/src/lib.rs", "crates/reasoner/src/lib.rs",
    "crates/compiler/src/v4_projection.rs",  # separate source export API
    "crates/pack/src/v4/matching_verification.rs",  # Kani
    "crates/pack/src/v4/index_selection.rs", "crates/pack/src/v4/matching_bounds.rs",  # Anneal
    # Adapters spanning multiple entries. The inventory does not certify whole files.
    "crates/compiler/src/v4.rs", "crates/compiler/src/v4_materialize.rs",
    "crates/pack/src/v4.rs", "crates/reasoner/src/v4.rs", "src/artifact.rs",
    "src/rdf_graph.rs", "src/query.rs", "src/shacl.rs",
}
ANNEAL = {"crates/pack/src/v4/index_selection/Proof", "crates/pack/src/v4/matching_bounds/Proof"}


def inventory(text):
    entries = {}
    for line in text.splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        key, capture, module, rust, *names = line.split()
        if not names or not re.fullmatch(r"[A-Z]+[1-9][0-9]*", key) or module in entries:
            raise ValueError(f"Invalid or duplicate proof registration {line}")
        entries[module] = (key, capture, rust, names)
    return entries


def validate(entries, document, rust_files, modules, previous=None):
    rows = {}
    for key, status, module in re.findall(
        r"^\| ([A-Z]+[0-9]+) \| [^|]+ \| \[([^]]+)\]\(\.\./([^()]+)\.lean\)", document, re.M
    ):
        if key in rows:
            raise ValueError(f"Duplicate contract {key}")
        rows[key] = (status, module)
    ids = {e[0] for e in entries.values()}
    if ids != rows.keys() or not MINIMUM <= ids:
        raise ValueError(f"Missing or extra contracts {(ids ^ rows.keys()) | (MINIMUM - ids)}")
    for k, (status, module) in rows.items():
        if status != "源码" or module not in entries or entries[module][0] != k:
            raise ValueError(f"{k} lacks registered source evidence")
    owners = {e[2] for e in entries.values()} | BOUNDARIES
    if rust_files != owners:
        raise ValueError(f"Review Rust module registration {rust_files ^ owners}")
    if modules != entries.keys() | ANNEAL:
        raise ValueError(f"Review Lean proof registration {modules ^ (entries.keys() | ANNEAL)}")
    # Two M6 modules both export evaluate_correct. Preserve each obligation.
    historical = {(k, m, n) for m, (k, _, _, names) in (previous or {}).items() for n in names}
    current = {(k, m, n) for m, (k, _, _, names) in entries.items() for n in names}
    if historical - current:
        raise ValueError(f"Removed registered contract theorems {historical - current}")
    return ids


def fresh(output, module, owners, root=ROOT):
    """Check local source timestamps, including transitive Lean specs.

    Generated and external modules are rebuilt by the production job. This
    local check does not replace extraction or authenticate compiled files.
    """
    if not output.is_file() or not output.stat().st_size:
        return False
    compiled = output.stat().st_mtime_ns
    todo = [module]
    seen = set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        if name in owners and (root / owners[name]).stat().st_mtime_ns > compiled:
            return False
        source = root / (name + ".lean")
        if not source.is_file() or source.stat().st_mtime_ns > compiled:
            return False
        imports = re.findall(r"^import\s+((?:src|crates)\.[\w.]+)", source.read_text(), re.M)
        todo.extend(dep.replace(".", "/") for dep in imports)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiled", action="store_true")
    parser.add_argument("--base", help="Git commit from the PR base")
    args = parser.parse_args()
    os.chdir(ROOT)
    entries = inventory(Path(REGISTRY).read_text())
    previous = {}
    if args.base:
        if not re.fullmatch("[a-f0-9]{40}", args.base):
            raise ValueError("Expected a full base commit ID")
        files = subprocess.check_output(["git", "ls-tree", args.base, "--", REGISTRY])
        if files:
            previous = inventory(subprocess.check_output(
                ["git", "show", f"{args.base}:{REGISTRY}"], text=True))
    roots = [Path("src"), *Path("crates").glob("*/src")]
    rust = {str(p) for root in roots for p in root.rglob("*.rs")}
    proofs = {str(p.with_suffix("")) for root in roots for p in root.rglob("*Proof.lean")}
    ids = validate(entries, Path("docs/core-coverage.md").read_text(), rust, proofs, previous)
    owners = {m: e[2] for m, e in entries.items()}
    complete = set(ids)
    missing = []
    for module, (key, capture, _, names) in entries.items():
        proof = Path(module + ".lean")
        source = proof.read_text()
        declarations = set(re.findall(r"^theorem\s+([\w.']+)", source, re.M))
        if set(names) - declarations or re.search(r"(?<![.\w])(sorry|admit)\b|^\s*axiom\s", source, re.M):
            raise ValueError(f"Check {key} declarations in {proof} for {names}")
        if args.compiled:
            folder = f"{capture}-source-lean" if capture in ("pack", "rule") else f"source-{capture}"
            output = Path("target") / folder / (module + ".olean")
            if not fresh(output, module, owners):
                missing.append(str(output))
                complete.discard(key)
    label = "Compiled source contracts" if args.compiled else "Registered source contracts"
    result = f"{label} {len(complete)}/{len(ids)} ({len(complete)/len(ids):.1%})"
    print(result)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            print(f"### {result}\n\nEach ID counts once. See docs/core-coverage.md for assumptions.", file=f)
    if missing:
        raise ValueError(f"Missing or stale Lean outputs {missing}")


if __name__ == "__main__":
    main()
