"""Audit the product contract surface, then challenge the Lean checker with SDK observations."""
import argparse
import copy
import json
import os
import re
import shutil
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
TABLE = ROOT / "scripts/product-api.tsv"
CHECK = ROOT / ".lake/build/bin/ontokiln-check-product"
GROUPS = {"build", "delivery", "query", "overlay", "validation", "control",
          "explanation", "scenario", "evolution"}


def split(cell):
    return [] if cell == "-" else cell.split(",")


def adapter_surface(doc):
    # rustdoc from the pinned default build. Scope: all free functions in
    # these seven modules plus selected associated and compiler entrypoints.
    result = {"prepare_sources", "PreparedSources::project", "Recipe::new", "Recipe::read",
              "Recipe::explainer", "Explainer::new", "Explainer::explain", "Explainer::verify",
              "Step::fact"}
    for module in ("artifact", "delivery", "diff", "identity", "scenario",
                   "engine/controlled", "engine/provenance"):
        directory = doc / module
        files = list(directory.glob("fn.*.html"))
        if not files:
            raise ValueError(f"no compiled rustdoc functions in {directory}")
        result.update(directory.name + "::" + f.name[3:-5] for f in files)
    return result


def bindings(text):
    result = set()
    for line in text.splitlines():
        if line and not line.startswith("#"):
            key, group, *cells = line.split("\t")
            for i, cell in enumerate(cells):
                result.update((key, group, i, name) for name in split(cell))
    return result


def preserve(base, text):
    # A theorem or entry cannot silently move off the product guarantee
    # it was originally intended to protect. Adding new bindings is fine.
    rel = TABLE.relative_to(ROOT).as_posix()
    if base and base.strip("0") and subprocess.check_output(
            ["git", "ls-tree", base, "--", rel], cwd=ROOT):
        previous = subprocess.check_output(["git", "show", f"{base}:{rel}"], cwd=ROOT, text=True)
        removed = bindings(previous) - bindings(text)
        if removed:
            raise ValueError(f"removed product obligations: {sorted(removed)}")


def inventory(text, capabilities, doc):
    rows = {}
    methods, adapters, features = [], [], []
    for line in text.splitlines():
        if not line or line.startswith("#"):
            continue
        key, group, engine, extra, features_here, theorems = line.split("\t")
        if (not re.fullmatch(r"AP[0-9]{2,}", key) or key in rows or group not in GROUPS
                or not split(theorems) or len(split(theorems)) != len(set(split(theorems)))
                or not (split(engine) or split(extra))):
            raise ValueError(f"invalid product entry {key}")
        rows[key] = group
        methods.extend(split(engine))
        adapters.extend(split(extra))
        features.extend(split(features_here))
    api = (ROOT / "scripts/engine-api.txt").read_text()
    expected = [line.split()[0] for line in api.splitlines() if line and not line.startswith("#")]
    ids = re.findall(r"^\| (AP[0-9]+) \|", (ROOT / "docs/product-api.md").read_text(), re.M)
    if sorted(ids) != sorted(rows):
        raise ValueError("documented product obligations and registry disagree")
    if sorted(methods) != sorted(expected):
        raise ValueError("product inventory and OntologyEngine entry points disagree")
    if sorted(features) != sorted(capabilities) or len(features) != len(set(features)):
        raise ValueError("product inventory and runtime capabilities disagree")
    if len(adapters) != len(set(adapters)) or set(rows.values()) != GROUPS:
        raise ValueError("duplicate adapter or missing capability group")
    public = adapter_surface(doc)
    if set(adapters) != public:
        raise ValueError(f"adapter inventory mismatch: {sorted(set(adapters) ^ public)}")
    return rows, len(methods), len(adapters)


def changes():
    # Each item replaces exactly one observation, leaving the others unchanged.
    # Result order: full, measured, prepared, plain, manifest, from_pack.
    # Second version: rebuild, measured rebuild, full, reloaded.
    first = ("originals", 0)
    yield "AP01", (*first, "physical"), []
    yield "AP02", ("originals", 2, "answers", 1, "results", "bindings"), []
    yield "AP03", ("projection", "documents", 0, "metadata"), []
    yield "AP03", ("projection", "selected_subjects"), []
    yield "AP03", ("projection", "documents", 0, "members"), [0]
    yield "AP03", ("projection", "direct"), [0]
    yield "AP04", ("inspect", "pack_version"), 3
    yield "AP04", ("inspect", "terms"), 0
    yield "AP04", ("originals", 3, "physical", 0, 2), ["unrelated"]
    yield "AP04", ("originals", 5, "physical", 0, 1), False
    yield "AP04", ("inspect", "quads"), 0
    yield "AP05", ("manifest", "pack_version"), 3
    yield "AP05", ("manifest", "pack", "bytes"), 0
    yield "AP05", ("manifest", "pack", "sha256"), "0" * 64
    yield "AP05", ("originals", 4, "answers", 2, "results", "bindings"), []
    yield "AP06", (*first, "answers", 0, "results", "bindings"), [{}]
    yield "AP06", (*first, "answers", 2, "results", "bindings"), []
    yield "AP06", (*first, "named", "results", "bindings"), []
    yield "AP07", (*first, "with_table", "results", "bindings"), []
    yield "AP07", (*first, "bad_table"), True
    yield "AP07", (*first, "missing_parameter"), True
    yield "AP07", (*first, "bound", "head", "vars"), ["s", "o"]
    yield "AP07", (*first, "lateral", "results", "bindings"), []
    yield "AP08", (*first, "asset"), ""
    yield "AP08", (*first, "staged", "boolean"), False
    yield "AP08", (*first, "after", "boolean"), True
    yield "AP09", ("rebuilt", 0, "validation", "report", "violations"), []
    yield "AP09", (*first, "validation", "report", "coverage"), []
    yield "AP09", (*first, "embedded", "conforms"), False
    yield "AP10", ("rebuilt", 0, "diagnostic", "report", "violations", 0,
                   "provenance", "shape_documents"), []
    for field, wrong in [("checked_shapes", 0), ("conforms", True), ("violations", 0)]:
        yield "AP10", ("source_diagnostic", field), wrong
    for field, wrong in [("coverage", []), ("conforms", True), ("target_count", 0)]:
        yield "AP10", ("source_diagnostic", "report", field), wrong
    for field, wrong in [("documents", []), ("graph_term", "<urn:other>")]:
        yield "AP10", ("source_diagnostic", "report", "violations", 0,
                       "provenance", "data", "quads", 0, field), wrong
    yield "AP11", (*first, "chain", "status"), "failed"
    yield "AP11", (*first, "bound_controlled", "answer"), None
    yield "AP11", ("controls", 2, "status"), "complete"
    for i in (1, 3, 4, 5, 6, 8, 9, 10, 11, 12):
        yield "AP11", ("controls", i, "answer"), {"head": {}, "boolean": False}
    yield "AP12", ("proof", "snapshot", "source_tree_digest"), "0" * 64
    yield "AP12", ("proof", "steps", 0, "sha256"), "0" * 64
    yield "AP12", ("recovered",), False
    yield "AP12", ("recipe", "rules", 0, "head", 1), "<urn:other>"
    yield "AP12", ("must_reject", "altered_rules"), True
    yield "AP12", ("last",), None
    yield "AP12", ("proof", "steps", 1, "refs"), [1]
    yield "AP12", ("proof", "steps", 1, "bindings"), [["?o", "<urn:y>"], ["?s", "<urn:a>"]]
    yield "AP12", ("proof", "steps", 0, "document_id"), "other"
    for i in range(5):
        yield "AP13", ("scenario_delivery", i), i != 0
    yield "AP13", ("request", "expect_version"), "0" * 64
    yield "AP13", ("request", "program", "query"), "ASK {}"
    yield "AP13", ("scenario", "version"), "0" * 64
    yield "AP13", ("scenario", "request_sha256"), "0" * 64
    yield "AP13", ("scenario", "semantic_fingerprint"), "0" * 64
    yield "AP13", ("scenario", "summary", "ask"), "certain_true"
    yield "AP13", ("scenario", "summary", "affects_results"), []
    yield "AP14", ("rebuilt", 0, "physical"), []
    yield "AP14", ("rebuilt", 1, "answers", 2, "results", "bindings"), []
    yield "AP14", ("rebuilt", 3, "validation", "conforms"), True
    yield "AP15", ("full_verified",), False
    yield "AP16", ("diff", "queries", 0, "closure", "rows", "removed", "count"), 1
    yield "AP16", ("diff", "queries", 0, "closure", "sequence_changed"), False
    yield "AP16", ("file_diff", "facts", "inferred", "removed", "count"), 0
    yield "AP16", ("file_diff", "after", "pack_sha256"), "0" * 64
    yield "AP16", ("diff", "shacl", "before", "conforms"), False
    yield "AP16", ("diff", "shacl", "after", "violations"), 0
    yield "AP16", ("file_diff", "shacl", "after", "targets"), 0
    yield "AP16", ("file_diff", "shacl", "before", "shape_sha256"), []
    yield "AP16", ("diff", "shacl", "violations", "added", "samples"), []
    yield "AP16", ("diff", "facts", "closure", "added", "samples"), [[None, "x", "y", "z"]]
    yield "AP16", ("diff", "after", "semantic_fingerprint"), "0" * 64
    yield "AP16", ("ask_diff", "changed"), False
    for group, key in [
        ("AP01", "stale_digest"), ("AP03", "invalid_projection"), ("AP04", "overwrite"),
        ("AP05", "other_pack"), ("AP09", "zero_depth"), ("AP12", "other_target"),
        ("AP12", "stale_recipe"), ("AP13", "stale_scenario"), ("AP15", "stale_rebuild"),
        ("AP16", "truncated_comparison"),
    ]:
        yield group, ("must_reject", key), True


def verify(path, valid, label):
    p = subprocess.run([CHECK, path], capture_output=True, text=True, timeout=20)
    if valid:
        if p.returncode or p.stdout.strip() != "accepted":
            raise RuntimeError(f"{label}: {p.stderr}{p.stdout}")
    elif p.returncode != 1 or not p.stderr.strip() or p.stdout.strip():
        raise RuntimeError(f"wrong observation survived or checker crashed at {label}: {p}")
    return p.stderr


def rust_mutants(root):
    # Build each variant in isolation from the real checkout. Rejecting a
    # compiler error, crashing, or failing at an unrelated check does not count.
    cases = [
        ("src/diff.rs", "output.count += n;", "output.count += n.min(1);",
         "inferred: wrong query comparison"),
        ("crates/reasoner/src/v4/controlled.rs", "Status::Truncated",
         "Status::Complete", "truncated_comparison: expected false, got true"),
        ("src/delivery.rs", "sources, profile, rules, |phase|",
         "sources, profile, &rules[..0], |phase|", "physical: different multisets"),
        ("src/scenario.rs", ".checked_sub(stage.distinct_facts as u64)",
         ".checked_sub(0)", "scenario_delivery:"),
        ("src/engine/provenance.rs", '"shape_documents": shape,',
         '"shape_documents": shape.into_iter().take(0).collect::<Vec<_>>(),', "violations:"),
    ]
    for folder in ("src", "crates", "contracts", "vendor"):
        shutil.copytree(ROOT / folder, root / folder)
    for name in ("Cargo.toml", "Cargo.lock", "build.rs", "rust-toolchain.toml"):
        shutil.copyfile(ROOT / name, root / name)
    (root / "examples").mkdir()
    shutil.copyfile(ROOT / "examples/product_api.rs", root / "examples/product_api.rs")
    env = os.environ.copy()
    if not env.get("ONTOKILN_BUILD_REVISION"):
        env["ONTOKILN_BUILD_REVISION"] = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    env["CARGO_PROFILE_DEV_DEBUG"] = "0"
    env["CARGO_TARGET_DIR"] = str(root / "target")
    trace = root / "mutant.json"
    for filename, good, bad, diagnostic in cases:
        path = root / filename
        source = path.read_text()
        if source.count(good) != 1:
            raise ValueError(f"stale Rust mutation in {filename}")
        path.write_text(source.replace(good, bad))
        subprocess.run(["cargo", "build", "--quiet", "--offline", "--locked", "--example",
                        "product_api"], cwd=root, env=env, check=True)
        trace.write_bytes(subprocess.check_output(
            [root / "target/debug/examples/product_api"], cwd=root, timeout=90))
        path.write_text(source)
        error = verify(trace, False, filename)
        if diagnostic not in error:
            raise RuntimeError(f"unexpected rejection in {filename}: {error}")
        print(f"Rejected independent Rust change in {filename}: {diagnostic}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, default=ROOT / "target/debug/examples/product_api")
    parser.add_argument("--doc", type=Path, default=ROOT / "target/doc/ontokiln")
    parser.add_argument("--rust-mutants", action="store_true")
    parser.add_argument("--base", help="Git commit from the PR base")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "trace.json"
        path.write_bytes(subprocess.check_output([args.binary], timeout=90))
        verify(path, True, "SDK")
        trace = json.loads(path.read_bytes())
        kernel = trace["kernel"]
        if kernel["contract_version"] != "ontokiln-core/v4" or kernel["pack_version"] != 4:
            raise ValueError("review the product contract for this version")
        caps = kernel["capabilities"]
        text = TABLE.read_text()
        preserve(args.base, text)
        rows, methods, adapters = inventory(text, caps, args.doc)
        tested = set()
        cases = list(changes())
        for key, fields, replacement in cases:
            bad = copy.deepcopy(trace)
            target = bad
            for field in fields[:-1]:
                target = target[field]
            if target[fields[-1]] == replacement:
                raise RuntimeError(f"ineffective mutation {fields}")
            target[fields[-1]] = replacement
            path.write_text(json.dumps(bad))
            verify(path, False, (key, fields))
            tested.add(key)
        if tested != set(rows):
            raise ValueError(f"missing or unregistered product controls {tested ^ set(rows)}")
        if args.rust_mutants:
            rust_mutants(Path(tmp))
        print(f"Model and SDK examples: {len(rows)} obligations in {len(GROUPS)} groups, "
              f"{methods} Engine methods, {adapters} adapter entries, {len(caps)} capabilities; "
              f"{len(cases)} wrong observations rejected")


if __name__ == "__main__":
    main()
