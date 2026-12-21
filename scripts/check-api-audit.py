"""Check traceability of the Core v4 audit, never infer a proof from a mapping."""
import argparse
from collections import defaultdict
from pathlib import Path
import re
import runpy
import subprocess
from typing import NamedTuple

import engine_api
import spec_matrix

ROOT = Path(__file__).resolve().parents[1]
DOC = Path("docs/core-v4-audit.md")
EVIDENCE = Path("scripts/api-evidence.tsv")
# Also applies to a new audit document, where there is no base map to compare.
COMMITMENT = {
    "query": "1", "overlay": "2", "control": "2", "build": "3", "validation": "3",
    "delivery": "4", "explanation": "5", "scenario": "6", "evolution": "7",
}


def records(path):
    for line in (ROOT / path).read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            yield line.split()


class Product(NamedTuple):
    engine: str
    adapters: str
    capabilities: str
    models: str
    group: str


def registries():
    product = {}
    for key, group, engine, extra, caps, models in records("scripts/product-api.tsv"):
        if key in product:
            raise ValueError(f"Duplicate product entry {key}")
        product[key] = Product(engine, extra, caps, models, group)
    source = defaultdict(list)
    for key, _, module, owner, *names in records("scripts/core-contracts.txt"):
        source[key].append((module, owner, names))
    methods = engine_api.registry((ROOT / engine_api.REGISTRY).read_text(), set(source))
    return product, source, methods


def rows(text, heading, width):
    """Read one simple table. The prose outside the table may change freely."""
    lines = text.splitlines()
    starts = [i for i, line in enumerate(lines) if line.startswith(f"| {heading} |")]
    if len(starts) != 1:
        raise ValueError(f"Expected one {heading} table")
    result = {}
    for line in lines[starts[0] + 2:]:
        if not line.startswith("|"):
            break
        cells = [cell.strip() for cell in line.strip().strip("|").split("|")]
        if len(cells) != width or not all(cells) or cells[0] in result:
            raise ValueError(f"Invalid or duplicate {heading} row: {line}")
        result[cells[0]] = cells[1:]
    return result


def links(text):
    for path in re.findall(r"\]\(([^)]+)\)", text):
        if path.startswith(("https://", "#")):
            continue
        target = (ROOT / DOC.parent / path.split("#")[0]).resolve()
        if not target.is_relative_to(ROOT) or not target.exists():
            raise ValueError(f"Invalid local audit link: {path}")


def mapping(text):
    groups = rows(text, "发布承诺", 4)
    api = rows(text, "合同", 6)
    trust = rows(text, "前提", 3)
    numbers = [label.split()[0] for label in groups]
    keys = [key for names, _, _ in groups.values() for key in names.split()]
    if sorted(numbers) != list("1234567") or sorted(keys) != sorted(api):
        raise ValueError("Expected seven commitments with each API assigned once")
    refs = {(title.split()[0], key) for title, (names, _, _) in groups.items()
            for key in names.split()}
    for key, (cores, *_) in api.items():
        refs.update((key, item) for item in cores.split())
    return groups, api, trust, refs


def assumptions_for(cell):
    return [] if cell == "-" else cell.split()


def audit(text, product, source, methods, previous=""):
    groups, api, trust, refs = mapping(text)
    if previous:
        _, prior, _, old_refs = mapping(previous)
        if old_refs - refs:
            raise ValueError(f"Review removed audit bindings: {sorted(old_refs - refs)}")
        for key, (_, assumptions, *_) in prior.items():
            if set(assumptions_for(api[key][1])) - set(assumptions_for(assumptions)):
                raise ValueError(f"Review wider trust assumptions for {key}")
    if set(api) != set(product):
        raise ValueError(f"Unmapped API contracts: {set(api) ^ set(product)}")
    for title, (keys, *_) in groups.items():
        for key in keys.split():
            if COMMITMENT.get(product[key].group) != title.split()[0]:
                raise ValueError(f"Wrong business commitment for {key}")
    owners = set()
    boundaries = set()
    mapped_methods = []
    for key, (cores, assumptions, target, control, status) in api.items():
        ids = cores.split()
        if not set(ids) <= source.keys() or len(ids) != len(set(ids)):
            raise ValueError(f"Unknown or repeated source contract in {key}")
        trusted = assumptions_for(assumptions)
        if not set(trusted) <= trust.keys() or set(ids) & trust.keys():
            raise ValueError(f"Invalid trusted boundary in {key}")
        if len(trusted) != len(set(trusted)):
            raise ValueError(f"Repeated trusted boundary in {key}")
        if not re.search(r"\]\([^)]+\)", target) or not control:
            raise ValueError(f"Missing implementation or counterexample for {key}")
        if status != "待证":
            match = re.fullmatch(r"\[已证\]\(([^)]+\.md)\)", status)
            if not match:
                raise ValueError(f"Missing reviewed evidence link for {key}")
            path = (ROOT / DOC.parent / match[1]).resolve()
            if path == ROOT / DOC or not path.is_relative_to(ROOT) or not path.is_file():
                raise ValueError(f"Invalid evidence path for {key}")
            evidence = path.read_text()
            citations = set(re.findall(r"`([^`\n]+#[^`\n]+)`", evidence))
            if not re.search(rf"\b{key}\b", evidence) or not any(
                    f"{module}#{name}" in citations
                    for entry in ids for module, _, names in source[entry]
                    if module != "src/engine/RoutesProof" for name in names):
                raise ValueError(f"Name the registered source theorem for {key}")
        owners.update(ids)
        boundaries.update(trusted)
        engine = product[key].engine
        for method in ([] if engine == "-" else engine.split(",")):
            mapped_methods.append(method)
            if method not in methods or methods[method][0] not in ids:
                raise ValueError(f"Missing Engine contract for {method} in {key}")
    if sorted(mapped_methods) != sorted(methods):
        raise ValueError("Engine method missing or mapped more than once")
    if owners != source.keys() or boundaries != trust.keys():
        raise ValueError(f"Unmapped source or boundary: {owners ^ source.keys()}, "
                         f"{boundaries ^ trust.keys()}")
    links(text)
    return groups, api


def evidence_inventory(text):
    result = {}
    for line in text.splitlines():
        if line and not line.startswith("#"):
            key, module, *cells = line.split("\t")
            if key in result or len(cells) != 3 or any(
                    "" in c.split(",") or len(set(c.split(","))) != len(c.split(","))
                    for c in cells):
                raise ValueError(f"Invalid evidence requirements for {key}")
            result[key] = (module, *(set(c.split(",")) for c in cells))
    return result


def reviewed_evidence(api, source, previous="", read=Path.read_text):
    """Require each decision's own locked statements and both kinds of control.

    This verifies references. Compilation, actual mutations and review of the
    refinement argument remain separate checks.
    """
    inventory = evidence_inventory(read(ROOT / EVIDENCE))
    if set(inventory) != set(api):
        raise ValueError("Expected one decision inventory per API")
    for key, (module, *old) in evidence_inventory(previous).items():
        if key not in inventory or inventory[key][0] != module or any(
                not a <= b for a, b in zip(old, inventory[key][1:])):
            raise ValueError(f"Removed evidence requirement for {key}")
    types = {(m, name) for m, name, _ in records("scripts/core-types.lock")}
    cases = {(c.key, c.model, c.witness) for c in
             spec_matrix.parse((ROOT / spec_matrix.REGISTRY).read_text())}
    controls = spec_matrix.rust_controls((ROOT / spec_matrix.RUST_CONTROLS).read_text())
    native = runpy.run_path(str(ROOT / "scripts/check-api-regressions.py"))["EXPECTED"]
    decisions = {m: k for k, group, m, *_ in records("scripts/core-contracts.txt")
                 if group in {"decisions", "rebuild"}}
    modules = [entry[0] for entry in inventory.values()]
    if len(set(modules)) != len(modules) or set(modules) != decisions.keys():
        raise ValueError("Each decision module must belong to exactly one API")
    unused = {case for case in cases if case[1] in {
        "src/engine/ContractDecisions", "src/delivery/Rebuild"}}
    paths = set()
    for key, (module, names, witnesses, mutations) in inventory.items():
        ids, _, _, _, status = api[key]
        owner = decisions.get(module)
        if owner not in ids.split():
            raise ValueError(f"Wrong source contract for {key}")
        model, scope, prefix = (
            ("src/delivery/Rebuild", "Rebuild.", "rebuild-") if key == "AP15" else
            ("src/engine/ContractDecisions", f"CoreV4.{key}.", f"decision-{key[2:]}")
        )
        registered = {n for m, _, ns in source[owner] if m == module for n in ns}
        if names != registered or any((module, scope + n) not in types for n in names):
            raise ValueError(f"Decision proofs do not match the registry for {key}")
        required_cases = {(owner, model, w) for w in witnesses}
        if not required_cases <= unused:
            raise ValueError(f"Missing or reused independent witness for {key}")
        unused -= required_cases
        if (mutations != {k for k in controls if k.startswith(prefix)}
                or not mutations <= native.keys()):
            raise ValueError(f"Missing paired Rust control for {key}")
        if status == "待证":
            continue
        path = (ROOT / DOC.parent / status.split("](")[1][:-1]).resolve()
        if path in paths:
            raise ValueError(f"Duplicate acceptance record for {key}")
        paths.add(path)
        evidence = read(path)
        if not evidence.startswith(f"# {key} "):
            raise ValueError(f"Expected a dedicated acceptance record for {key}")
        links(evidence)
        cited = set(re.findall(r"`([^`\n]+)`", evidence))
        required = ({f"{module}#{n}" for n in names} | witnesses | mutations |
                    {native[k][1] for k in mutations})
        if required - cited:
            raise ValueError(f"Missing {key} evidence: {sorted(required - cited)}")
        all_proofs = {f"{m}#{n}" for group in source.values() for m, _, ns in group for n in ns}
        invalid = {x for x in cited if re.fullmatch(r"(src|crates)/[\w/]+Proof#\w+", x)} - all_proofs
        if invalid:
            raise ValueError(f"Invalid source citations for {key}: {sorted(invalid)}")
    if unused:
        raise ValueError(f"Unassigned independent witnesses: {sorted(unused)}")


def remaining(groups, api):
    """Direct AP requirements and the controlled-read dependency of promise 1.

    Consumers composing several features must also check the features they use.
    Empty results mean that the listed A obligations have records, never that
    the current run of the Lean, dependency or performance jobs has succeeded.
    """
    pending = {key for key, row in api.items() if row[-1] == "待证"}
    open_by_feature = {}
    for title, (keys, *_) in groups.items():
        required = set(keys.split())
        if title.split()[0] == "1":
            required.add("AP11")
        open_by_feature[title] = sorted(pending & required)
    return pending, open_by_feature


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--base", help="Git commit for the previous audit")
    parser.add_argument("--show", help="Print the implementation and proof references for one AP")
    parser.add_argument("--require-closed", action="store_true",
                        help="Return nonzero for any open A obligation, or only --show APxx")
    args = parser.parse_args()
    previous = previous_requirements = ""
    if args.base and args.base.strip("0"):
        if not re.fullmatch("[0-9a-f]{40}", args.base):
            parser.error("expected a full base commit ID")
        if subprocess.check_output(["git", "ls-tree", args.base, "--", DOC], cwd=ROOT):
            previous = subprocess.check_output(
                ["git", "show", f"{args.base}:{DOC}"], cwd=ROOT, text=True)
        if subprocess.check_output(["git", "ls-tree", args.base, "--", EVIDENCE], cwd=ROOT):
            previous_requirements = subprocess.check_output(
                ["git", "show", f"{args.base}:{EVIDENCE}"], cwd=ROOT, text=True)
    product, source, methods = registries()
    groups, api = audit((ROOT / DOC).read_text(), product, source, methods, previous)
    reviewed_evidence(api, source, previous_requirements)
    print(f"Audit mapping only: {len(groups)} commitments, {len(api)} API contracts, "
          f"{len(source)} source contracts. No end-to-end proof inferred.")
    pending, by_feature = remaining(groups, api)
    print(f"Reviewed A records: {len(api) - len(pending)}/{len(api)}. "
          f"Commitments with no open A rows: {sum(not items for items in by_feature.values())}/{len(groups)}.")
    if not args.show:
        for title, items in by_feature.items():
            print(title, " ".join(items) if items else "A records complete", sep=" | ")
    if args.show:
        key = args.show
        if key not in api:
            parser.error(f"unknown API contract {key}")
        print(key, next(title for title, (keys, _, _) in groups.items() if key in keys.split()))
        item = product[key]
        print("Engine / adapters / capabilities / model theorems:",
              item.engine, item.adapters, item.capabilities, item.models, sep="\n")
        cores, trusted, target, control, status = api[key]
        print("External assumptions:", trusted)
        print(target, control, status, sep="\n")
        print("Related source evidence (including upstream and route checks):")
        for entry in cores.split():
            for module, owner, names in source[entry]:
                print(entry, owner, module + ".lean", *names)
    if args.require_closed and (args.show in pending if args.show else pending):
        raise SystemExit("Open A obligations: " + (args.show or " ".join(sorted(pending))))


if __name__ == "__main__":
    main()
