"""Check traceability of the Core v4 audit, never infer a proof from a mapping."""
import argparse
from collections import defaultdict
from pathlib import Path
import re
import subprocess

import engine_api

ROOT = Path(__file__).resolve().parents[1]
DOC = Path("docs/core-v4-audit.md")


def records(path):
    for line in (ROOT / path).read_text().splitlines():
        if line.strip() and not line.startswith("#"):
            yield line.split()


def registries():
    product = {}
    for key, _, engine, extra, caps, models in records("scripts/product-api.tsv"):
        if key in product:
            raise ValueError(f"Duplicate product entry {key}")
        product[key] = (engine, extra, caps, models)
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
        engine = product[key][0]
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
    previous = ""
    if args.base and args.base.strip("0"):
        if not re.fullmatch("[0-9a-f]{40}", args.base):
            parser.error("expected a full base commit ID")
        if subprocess.check_output(["git", "ls-tree", args.base, "--", DOC], cwd=ROOT):
            previous = subprocess.check_output(
                ["git", "show", f"{args.base}:{DOC}"], cwd=ROOT, text=True)
    product, source, methods = registries()
    groups, api = audit((ROOT / DOC).read_text(), product, source, methods, previous)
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
        print("Engine / adapters / capabilities / model theorems:", *product[key], sep="\n")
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
