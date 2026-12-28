#!/usr/bin/env python3
"""Check the behavior inventory and, on the positive CI shard, Lean outputs."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

import core_obligations as obligations
import engine_api
import spec_matrix

ROOT = Path(__file__).resolve().parents[1]
REGISTRY = "scripts/core-contracts.txt"
MINIMUM = {f"{k}{i}" for k, n in dict(C=4, M=7, P=9, Q=4, E=2, S=4, K=25).items()
           for i in range(1, n + 1)}
# These are not extra proofs. Changes here still trigger the production jobs.
BOUNDARIES = {
    "src/scenario.rs", "src/diff.rs",  # v1 replay and comparison adapters
    # Cross-version adapters also have scoped decision proofs.
    "crates/compiler/src/v4/reuse.rs", "crates/compiler/src/v4_materialize/incremental.rs",
    "crates/compiler/src/v4_materialize/witness.rs",  # offline reconstruction and replay
    "src/engine/governed.rs",  # SPARQL and result serialization adapters
    "src/engine/provenance.rs",  # opt-in post-validation SHACL document diagnostics
    "src/shacl/profile.rs",  # optional validation wall-clock measurements only
    "src/engine/controlled.rs", "crates/reasoner/src/v4/controlled.rs",  # SPARQL diagnostics adapters
    "src/main.rs", "src/identity.rs", "src/lib.rs",  # CLI and entry points
    "crates/compiler/src/lib.rs", "crates/pack/src/lib.rs", "crates/reasoner/src/lib.rs",
    "crates/compiler/src/v4_projection.rs",  # separate source export API
    "crates/pack/src/v4/matching_verification.rs",  # Kani
    "crates/pack/src/v4/index_selection.rs", "crates/pack/src/v4/matching_bounds.rs",  # Anneal
    # Adapters spanning multiple entries. The inventory does not certify whole files.
    "crates/pack/src/v4.rs", "crates/reasoner/src/v4.rs", "src/artifact.rs",
    "src/rdf_graph.rs", "src/query.rs", "src/shacl.rs",
    "src/shacl/pairs.rs",  # S3 adapter over RDF term sets and external SPARQL comparisons
    "src/shacl/shapes.rs",  # SHACL term reads through the checked Pack union
}
ANNEAL = {"crates/pack/src/v4/index_selection/Proof", "crates/pack/src/v4/matching_bounds/Proof"}


def inventory(text):
    entries = {}
    for line in text.splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        key, capture, module, rust, *names = line.split()
        if (not names or len(names) != len(set(names))
                or not re.fullmatch(r"[A-Z]+[1-9][0-9]*", key) or module in entries):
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
    for module, (_, capture, owner, _) in (previous or {}).items():
        if entries[module][1:3] != (capture, owner):
            raise ValueError(f"Changed production binding for {module}")
    return ids


def check_totals(document, entries, specs, cases, controls, methods):
    """Keep the published inventory distinct from proof execution results."""
    expected = {
        "行为合同": len({entry[0] for entry in entries.values()}),
        "证明模块": len(entries),
        "Engine 公开方法": len(methods),
        "必需定理": len(obligations.keys(entries)),
        "其中入口语法检查": len(entries["src/engine/RoutesProof"][3]),
        "规格依赖声明": len(specs),
        "错误规格": len(cases),
        "Rust 变体": len(controls),
        "其中 API 接线变体": sum(name.startswith("api-") for name in controls),
    }
    for label, count in expected.items():
        values = re.findall(rf"^\| {re.escape(label)} \| (\d+) \|", document, re.M)
        if values != [str(count)]:
            raise ValueError(f"Review coverage table {label}: expected {count}, found {values}")


def fresh(output, module, owners, root=ROOT):
    """Check local source timestamps, including transitive Lean specs.

    Generated and external modules are rebuilt by the production job. This
    local check does not replace extraction or authenticate compiled files.
    """
    if not output.is_file() or not output.stat().st_size:
        return False
    compiled = output.stat().st_mtime_ns
    if (root / (module + ".lean")).is_file() and "import DecisionRust" in (
            root / (module + ".lean")).read_text().splitlines():
        # Every invocation regenerates one shared module. A change to a
        # secondary input (including our two local patches) invalidates it.
        tool = root / "scripts/ast-edges"
        files = [*tool.glob("src/**/*.rs"), tool / "Cargo.toml", tool / "Cargo.lock",
                 root / "scripts/check-lean-decisions.sh",
                 root / "vendor/spareval/src/eval.rs", root / "vendor/spareval/src/control.rs",
                 root / "vendor/spareval/src/rows.rs", root / "vendor/spareval/src/expression.rs",
                 root / "vendor/sparopt/src/optimizer.rs",
                 *(root / path for path in set(owners.values()) | BOUNDARIES)]
        if any(path.stat().st_mtime_ns > compiled for path in files):
            return False
    if module == "src/delivery/RebuildProof":
        inputs = ["src/main.rs", "src/engine.rs", "crates/reasoner/src/v4.rs",
                  "crates/pack/src/v4.rs", "scripts/ast-edges/Cargo.toml",
                  "scripts/ast-edges/Cargo.lock", "scripts/ast-edges/src/main.rs",
                  "scripts/ast-edges/src/api.rs", "scripts/ast-edges/src/rebuild.rs",
                  "scripts/check-lean-rebuild.sh"]
        if any((root / path).stat().st_mtime_ns > compiled for path in inputs):
            return False
    if module.endswith(("/WalkProof", "/TraversalProof")):
        extra = ["scripts/ast-edges/Cargo.toml", "scripts/ast-edges/Cargo.lock",
                 "scripts/ast-edges/src/main.rs", "scripts/check-lean-traversal.sh"]
        if module.endswith("/WalkProof"):
            extra.extend(["scripts/ast-edges/src/blank_scope.rs", "src/engine.rs"])
        if any((root / path).stat().st_mtime_ns > compiled for path in extra):
            return False
    todo = [module]
    seen = set()
    while todo:
        name = todo.pop()
        if name in seen:
            continue
        seen.add(name)
        if name == "src/engine/RoutesProof":
            inputs = ["src/engine.rs", "src/engine/isolation.rs", "src/query.rs", "src/artifact.rs", "src/shacl.rs",
                      "src/shacl/shapes.rs", "src/rdf_graph.rs",
                      "crates/compiler/src/v4.rs", "crates/compiler/src/v4_materialize.rs",
                      "crates/pack/src/v4.rs", "crates/reasoner/src/v4.rs",
                      "scripts/ast-edges/Cargo.toml", "scripts/ast-edges/Cargo.lock",
                      "scripts/ast-edges/src/main.rs", "scripts/ast-edges/src/api.rs",
                      "scripts/check-lean-api.sh", "scripts/check-lean-lifecycle.sh"]
            if any((root / path).stat().st_mtime_ns > compiled for path in inputs):
                return False
        if name in owners and (root / owners[name]).stat().st_mtime_ns > compiled:
            return False
        source = root / (name + ".lean")
        if not source.is_file() or source.stat().st_mtime_ns > compiled:
            return False
        imports = re.findall(r"^import\s+([\w.]+)", source.read_text(), re.M)
        for dep in imports:
            path = dep.replace(".", "/")
            if path.startswith(("src/", "crates/")) or (root / (path + ".lean")).is_file():
                todo.append(path)
    return True


def check_declarations(source, key, proof, names):
    # Fast registration diagnostics. Only the Lean environment supplies type evidence.
    declarations = set(re.findall(r"^theorem\s+([\w.']+)", source, re.M))
    trivial = re.search(r"^theorem\s+[\w.']+\s*:\s*True\s*:=", source, re.M)
    if (set(names) - declarations or trivial or
            re.search(r"(?<![.\w])(sorry|admit)\b|^\s*axiom\s", source, re.M)):
        raise ValueError(f"Check {key} declarations in {proof} for {names}")


def from_base(base, path):
    if not base or not subprocess.check_output(["git", "ls-tree", base, "--", path]):
        return ""
    return subprocess.check_output(["git", "show", f"{base}:{path}"], text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--compiled", action="store_true")
    mode.add_argument("--print-types", action="store_true",
                      help="Print a candidate type inventory for review. Does not approve it.")
    mode.add_argument("--print-specs", action="store_true",
                      help="Print candidate hashes for declarations used by the reviewed types.")
    parser.add_argument("--base", help="Git commit from the PR base")
    args = parser.parse_args()
    os.chdir(ROOT)
    entries = inventory(Path(REGISTRY).read_text())
    if args.base and not re.fullmatch("[a-f0-9]{40}", args.base):
        raise ValueError("Expected a full base commit ID")
    previous = inventory(from_base(args.base, REGISTRY))
    roots = [Path("src"), *Path("crates").glob("*/src")]
    rust = {str(p) for root in roots for p in root.rglob("*.rs")}
    # K14 covers the patched evaluator cursor in the vendored crate.
    rust.add("vendor/spareval/src/eval.rs")
    proofs = {str(p.with_suffix("")) for root in roots for p in root.rglob("*Proof.lean")}
    document = Path("docs/core-coverage.md").read_text()
    ids = validate(entries, document, rust, proofs, previous)
    cases = spec_matrix.validate(Path(spec_matrix.REGISTRY).read_text(), ids,
                                 from_base(args.base, spec_matrix.REGISTRY))
    controls = spec_matrix.validate_rust(Path(spec_matrix.RUST_CONTROLS).read_text(),
                                         from_base(args.base, spec_matrix.RUST_CONTROLS))
    methods = engine_api.registry(Path(engine_api.REGISTRY).read_text(), ids,
                                  from_base(args.base, engine_api.REGISTRY))
    printing = args.print_types or args.print_specs
    if not printing:
        expected = obligations.approved(Path(obligations.LOCK).read_text())
        old = obligations.approved(from_base(args.base, obligations.LOCK))
        obligations.check_lock(entries, expected, old)
        specs = obligations.read_specs(Path(obligations.SPECS).read_text())
        if not specs:
            raise ValueError("Empty Lean specification inventory")
        previous_specs = obligations.read_specs(from_base(args.base, obligations.SPECS))
        obligations.check_specs(previous_specs, specs, allow_additions=True)
        check_totals(document, entries, specs, cases, controls, methods)
    owners = {m: e[2] for m, e in entries.items()}
    complete = set(ids)
    missing = []
    for module, (key, capture, _, names) in entries.items():
        proof = Path(module + ".lean")
        check_declarations(proof.read_text(), key, proof, names)
        if args.compiled or printing:
            output = obligations.folder(capture) / (module + ".olean")
            if not fresh(output, module, owners):
                missing.append(str(output))
                complete.discard(key)
    if printing:
        if missing:
            raise ValueError(f"Missing or stale Lean outputs {missing}")
        observed, dependencies, premises = obligations.compiled_evidence(entries)
        if args.print_specs:
            print("# Lean 4.36.0 | module\tdeclaration\tSHA-256 of elaborated declaration")
            for (module, name), digest in sorted(dependencies.items()):
                print(module, name, digest, sep="\t")
            return
        print("# Production Lean 4.36.0 | module  full theorem name  SHA-256 of elaborated type")
        for (module, _), (qualified, digest) in sorted(observed.items()):
            print(module, qualified, digest)
        return
    audit = ""
    if args.compiled and not missing:
        boundaries = set()
        observed, dependencies, premises = obligations.compiled_evidence(entries, boundaries)
        required = {
            *(("cost", "rust", "DecisionRust", "Captured." + name) for name in (
                "cut stride unionWindow rejectOutput outputOffset outputWindow "
                "ioTermEnds ioTermWidths ioManifestDelivery nativeWork classWidth publicSlots publicSlotIndex "
                "bodySize pageSize newPage overBudget peak release fixedPivot variablePivot "
                "bucketRoute bucketTick bucketEnd ospColumn posColumn indexWidth indexWindowEnd continueIndex iriEligible iriHit "
                "radixByte radixVariation radixInOutput radixCompactSpan spoGraphRuns spoTakeHead spoObject spoPredicate spoSubject spoCountFits "
                "firstWidth growth mergeMore span increment requestsDelta scansDelta planDelta runtimeFits "
                "joinsDelta pathsDelta sortsDelta badRelease outstanding deliver hashSlot hashResume hashFallback "
                "frontierLimit ruleSeedRows wordOutputAdvance localTermCount localTermLookup sourceLiteralByte sourceLiteralUse sourceLiteral accessCost probePackHead probeHeadBucket sameFixed emptyBodyInterval repeatCost repeatPrefix usePivotKey headMinimum headProbeUpper ruleHeadLookup hashWords room useKey preferHash "
                "leftFallback needsFloor optionalTerminalRows bitmapWords entryWords preferBits keepKey "
                "shaclWireCharge shaclWireStringBytes shaclWireOrder shaclWireSame shaclWireMixedOrder "
                "headBlockRanks headBlockBuildWork headBlockProbePrice headBlockProbeUpper "
                "headBitmapPrefix headBitmapWords headBitmapSlot headBitmapMask headBitmapFresh headBitmapClear "
                "headBitmapCharge headBitmapCutoff headBitmapUpper "
                "headBucketFactor headBucketKey headBucketPackKey headBucketHalf headBucketSegment headBucketTight "
                "trueAnd falseAnd evalCharge stratum ceilSample useSample scaleSample singletonWitness "
                "correlatedPrefix exactPrefix partialPrefix overlapBudget transposedOverlapBudget overlapLeft overlapRight countBucketEntry hashProbeWork batchRead extraWork dropTable reclaimable raisePeak tryBlocks tryRuleBind wholeWordBytes"
            ).split()),
            ("rebuild", "rust", "RebuildRust", "Rebuild.extracted"),
            *(("decisions", "rust", "DecisionRust", "Captured." + name) for name in (
                "profiles directGuard preparedGuard seed document slot selected "
                "projectLimit0 projectLimit1 projectLimit2 projectLimit3 projectLimit4 projectLimit5 "
                "inspect termRange endOfPack inventory metadata compiler version doc publish ioWriteLayout ioReadLayout ioManifestDelivery "
                "rejectToken localRead add subtract multiply columns badHeader badRow allowDerived assetLimit "
                "followSibling shaclViolationRows cachedShaclConforms "
                "sameEdge subject object compared shapeTag packTag annotate "
                "overBudget overRows deliver exhausted source allUsed "
                "worldBudget everyWorld charge reuse fresh recipeChanged recompute active keep "
                "balance removed sample complete "
                "links depth reversePath wholeGraph framed worldRequest domain differences inject "
                "completeWorld mapped delta restore receipt recipeRejected refusedRule deliverProof "
                "integer nonNegativeInteger positiveInteger nonPositiveInteger negativeInteger correlate "
                "rdfRow stageCounts latch timeout peak release planDenied extended schema inverse cursor "
                "oneEdge endpoints emitBuild skipPair positive termCount fallback u32Width u64Width "
                "offsets install change gone arrived projection shapes"
            ).split()),
            *((group, "rust", "ManifestRust", "ontokiln.engine.charge_derived")
              for group in ("manifest", "lifecycle")),
            ("dataset", "rust", "DatasetRust", "ontokiln_reasoner.v4.delivery.names_for"),
            ("dataset", "rust", "DatasetRust", "ontokiln_reasoner.v4.delivery.plan"),
            ("dataset", "rust", "DatasetRust", "ontokiln_reasoner.v4.delivery.dispatch"),
            *(("lifecycle", "rust", "DatasetRust", f"ontokiln_reasoner.v4.delivery.{name}")
              for name in ("next_named", "next_added", "next_base", "next_union",
                           "register", "names_for", "plan", "dispatch")),
            *(("lifecycle", "rust", "FullPack", f"ontokiln_pack.v4.matching_kernel.{ty}.next")
              for ty in ("Matches.Insts.CoreIterTraitsIteratorIteratorPairUsizeArrayU324",
                         "UnionTriples.Insts.CoreIterTraitsIteratorIteratorArrayU323")),
            ("lifecycle", "rust", "DatasetRust", "ontokiln_reasoner.v4.overlay.build"),
            ("lifecycle", "rust", "DatasetRust", "ontokiln_reasoner.v4.overlay.internalize"),
            ("lifecycle", "rust", "DatasetRust", "ontokiln_reasoner.v4.overlay.matches"),
            ("lifecycle", "rust", "DatasetRust", "ontokiln_reasoner.v4.overlay.base"),
            ("lifecycle", "rust", "FullPack", "ontokiln_pack.v4.PackV4.union_triples"),
            ("lifecycle", "rust", "FullPack", "ontokiln_pack.v4.matching.PackV4.matching"),
            ("lifecycle", "rust", "DatasetRust", "ontokiln_reasoner.v4.delivery.project"),
            ("lifecycle", "rust", "DatasetRust", "ontokiln_reasoner.v4.delivery.bound"),
        }
        if not required <= boundaries:
            raise ValueError(f"Missing captured graph operations {sorted(required - boundaries)}")
        edges = ["capture\tkind\tmodule\tdeclaration"]
        edges.extend("\t".join(edge) for edge in sorted(boundaries))
        Path("target/core-boundaries.tsv").write_text("\n".join(edges) + "\n")
        obligations.compare(expected, observed)
        obligations.check_specs(specs, dependencies)
        engine_api.audit(methods)
        # Only outer proof arguments are counted. A search finding no
        # contradiction does not construct an inhabitant of the assumptions.
        rows = ["contract\tmodule\ttheorem\touter_proof_arguments"]
        for (module, name), count in sorted(premises.items()):
            rows.append(f"{entries[module][0]}\t{module}\t{observed[module, name][0]}\t{count}")
        Path("target/core-premises.tsv").write_text("\n".join(rows) + "\n")
        conditional = sum(n > 0 for n in premises.values())
        audit = (f"Checked {len(observed)}/{len(expected)} theorem types and axioms "
                 f"in {len(entries)} modules and {len(dependencies)} local specification dependencies. "
                 f"Listed {len(boundaries)} captured Rust and library dependencies by capture. "
                 f"Checked registration and omission of {len(methods)} public Engine methods. "
                 f"Screened {len(premises)} theorems for contradictory premises "
                 f"({conditional} with outer proof arguments, {sum(premises.values())} arguments). "
                 "This is not a proof of satisfiability or specification completeness.")
        print(audit, flush=True)
        subprocess.run([sys.executable, "scripts/test-lean-audit.py"], check=True)
        subprocess.run([sys.executable, "scripts/check-spec-controls.py"], check=True)
    label = "Compiled source contracts" if args.compiled else "Registered source contracts"
    result = f"{label} {len(complete)}/{len(ids)} ({len(complete)/len(ids):.1%})"
    print(result)
    if os.getenv("GITHUB_STEP_SUMMARY"):
        with open(os.environ["GITHUB_STEP_SUMMARY"], "a") as f:
            print(f"### {result}\n\nEach ID counts once. See docs/core-coverage.md for assumptions.", file=f)
            if audit:
                print(f"\n{audit}", file=f)
    if missing:
        raise ValueError(f"Missing or stale Lean outputs {missing}")


if __name__ == "__main__":
    main()
