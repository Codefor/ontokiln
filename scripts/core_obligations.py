"""Compare the reviewed interfaces with declarations loaded by pinned Lean."""
from collections import defaultdict
from filecmp import cmp
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

LOCK = "scripts/core-types.lock"
SPECS = "scripts/core-specs.lock"


def folder(capture):
    if capture == "cost":
        return Path("target", "source-decisions")
    if capture in ("pack", "rule"):
        return Path("target", f"{capture}-source-lean")
    return Path("target", f"source-{capture}")


def keys(entries):
    return {(module, name) for module, (_, _, _, names) in entries.items() for name in names}


def approved(text):
    result = {}
    for line in text.splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        module, qualified, digest = line.split()
        key = module, qualified.split(".")[-1]
        if key in result or not re.fullmatch("[0-9a-f]{64}", digest):
            raise ValueError(f"Invalid or duplicate type approval {line}")
        result[key] = (qualified, digest)
    return result


def check_lock(entries, expected, previous=None):
    diff = keys(entries) ^ expected.keys()
    if diff:
        raise ValueError(f"Unmatched theorem approvals {sorted(diff)}")
    for key, value in (previous or {}).items():
        if expected.get(key) != value:
            raise ValueError(f"Changed approved proposition {key}. Retain the original obligation.")


def read_specs(text):
    result = {}
    for line in text.splitlines():
        if not line.strip() or line.startswith("#"):
            continue
        module, name, digest = line.split("\t")
        if (not name or not module or (module, name) in result
                or not re.fullmatch(r"[0-9a-f]{64}", digest)):
            raise ValueError(f"Invalid or duplicate definition approval {line}")
        result[module, name] = digest
    return result


def check_specs(expected, actual, *, allow_additions=False):
    changed = {key for key in expected if actual.get(key) != expected[key]}
    if not allow_additions:
        changed.update(actual.keys() - expected.keys())
    if changed:
        raise ValueError(f"Changed Lean specification dependencies {sorted(changed)}")


PROJECT = "ontokiln_reasoner.v4.delivery.project._proof_2"
SCAN = "ontokiln_reasoner.v4.delivery.Scan._proof_1"


def inspect_group(lean, paths, obligations, specs, boundaries=None, required=(), dataset=None,
                  projected=None):
    """Each capture has its own generated Rust namespace and import roots."""
    def fingerprint(key, encoded):
        if projected is not None:
            # Predict the joint expression from the independent capture. Only
            # the exact closed proof reference can move, never a type or value.
            old = f'["const","`{PROJECT}","[]"]'
            new = f'["const","`{SCAN}","[]"]'
            projected[key] = sha256(encoded.replace(old, new).encode()).hexdigest()
        return sha256(encoded.encode()).hexdigest()

    with TemporaryDirectory() as tmp:
        todo = Path(tmp, "obligations")
        todo.write_text("".join(f"{mod.replace('/', '.')} {n}\n" for mod, n in sorted(obligations)))
        source = Path(tmp, "Inspect.lean")
        imports = "".join(f"import {m.replace('/', '.')}\n" for m in sorted({m for m, _ in obligations}))
        source.write_text(imports + Path("scripts/InspectObligations.lean").read_text())
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, paths)), CORE_OBLIGATIONS=str(todo))
        result = subprocess.run([lean, "-DwarningAsError=true", source], env=env,
                                stdout=subprocess.PIPE, text=True, check=False)
    if result.returncode:
        diagnostics = [line for line in result.stdout.splitlines() if not line.startswith(("OBLIGATION ", "SPEC ", "PREMISES ", "BOUNDARY ", "DATASET "))]
        raise RuntimeError("Lean obligation audit failed\n" + "\n".join(diagnostics))
    observed, premises = {}, {}
    local = set()
    for line in result.stdout.splitlines():
        if line.startswith("DATASET "):
            if dataset is not None:
                name, decl = json.loads(line[8:])
                if name in dataset:
                    raise ValueError(f"Duplicate Dataset declaration {name}")
                if name in (PROJECT, SCAN) and decl[2] != "theorem":
                    raise ValueError(f"Expected generated array bound theorem {name}")
                dataset[name] = sha256(json.dumps(decl, separators=(",", ":")).encode()).hexdigest()
            continue
        if line.startswith("BOUNDARY "):
            kind, module, name = json.loads(line[9:])
            # A capture may not supply a module under a reserved library prefix.
            if kind == "library" and (Path(paths[0]) / (module.replace(".", "/") + ".olean")).exists():
                raise ValueError(f"Local module shadows library boundary {module}")
            if boundaries is not None:
                boundaries.add((kind, module, name))
            continue
        if line.startswith("PREMISES "):
            _, module, name, count = line.split()
            key = module.replace(".", "/"), name
            if key in premises or not count.isdecimal():
                raise ValueError(f"Invalid premise audit for {key}")
            premises[key] = int(count)
            continue
        if line.startswith("SPEC "):
            encoded = line[5:]
            module, name, _ = json.loads(encoded)
            decl = module.replace(".", "/"), name
            digest = fingerprint(("spec", decl), encoded)
            # The lifecycle and standalone captures may share a dependency.
            # Never let a second, different definition overwrite the first.
            if decl in local or specs.setdefault(decl, digest) != digest:
                raise ValueError(f"Duplicate or inconsistent Lean dependency {decl}")
            local.add(decl)
            continue
        if not line.startswith("OBLIGATION "):
            continue
        _, module, name, qualified, encoded = line.split(" ", 4)
        key = module.replace(".", "/"), name
        if key in observed:
            raise ValueError(f"Duplicate Lean evidence {key}")
        observed[key] = (qualified, fingerprint(("type", key), encoded))
    # A dependency seen in a previous capture cannot stand in for this one.
    missing = set(required) - local
    if missing:
        raise ValueError(f"Missing shared specification in this capture: {sorted(missing)}")
    if observed.keys() != obligations:
        raise ValueError(f"Incomplete Lean audit {observed.keys() ^ obligations}")
    if premises.keys() != obligations:
        raise ValueError(f"Incomplete premise audit {premises.keys() ^ obligations}")
    return observed, premises


def compare_dataset(standalone, joint):
    if not standalone or not joint:
        raise ValueError("Missing Dataset translation in standalone or lifecycle proof")
    changed = sorted(name for name in standalone.keys() | joint.keys()
                     if standalone.get(name) != joint.get(name))
    if changed:
        raise ValueError(f"Dataset translation differs across proof groups: {changed}")


def compare_pulls(isolated, local, generated, projected, result, specs, joint):
    if SCAN in generated or PROJECT not in generated or generated[PROJECT] != joint.get(SCAN):
        raise ValueError("Inconsistent generated array bound proofs")
    for key, (name, _) in isolated.items():
        if result.get(key) != (name, projected["type", key]):
            raise ValueError(f"Joint pull proposition differs for {key}")
    for key in local:
        if specs.get(key) != projected["spec", key]:
            raise ValueError(f"Joint pull dependency differs for {key}")


def check_pulls(lean, deps, obligations, result, specs, joint):
    """Keep the original pull approvals and check their joint elaboration independently."""
    modules = {f"crates/reasoner/src/v4/{name}Proof" for name in (
        "Graph", "Indexed", "RequestOverlay", "Dynamic", "Pull", "Cursor")}
    selected = {key for key in obligations if key[0] in modules}
    if {m for m, _ in selected} != modules:
        raise ValueError("Missing independent pull obligations")
    paths = [folder("pulls"), os.environ["PACK_AENEAS_LIB"], deps]
    local, generated, projected = {}, {}, {}
    isolated, _ = inspect_group(lean, paths, selected, local, dataset=generated, projected=projected)
    compare_pulls(isolated, local, generated, projected, result, specs, joint)
    # The raw isolated fingerprints still go through both locks.
    result.update(isolated)
    specs.update(local)


def inspect_deliveries(lean, paths, specs, group, boundaries):
    # Other lifecycle theorems use the same Rust functions. Audit each root
    # independently so a disconnected callback cannot borrow their edges.
    evaluate = ("crates/reasoner/src/v4/DynamicProof", "DatasetRoute.Dynamic.evaluate")
    supplies = ("src/engine/BudgetDeliveryProof", "Lifecycle.Supplies")
    build = ("rust", "DatasetRust", "ontokiln_reasoner.v4.overlay.build")
    charge = ("rust", "ManifestRust", "ontokiln.engine.charge_derived")
    batch = ("src/engine/ChargeProof", "DerivedBudget.batch")
    matching = ("rust", "FullPack", "ontokiln_pack.v4.matching.PackV4.matching")
    derive = ("rust", "ManifestRust", "ontokiln.engine.isolation.derive")
    roots = {
        ("src/engine/DerivedChainProof", "chain_answers"): ({
            supplies, batch,
            ("src/engine/DerivedChainProof", "DerivedChain.pass"),
            ("src/engine/DerivedReadProof", "DerivedRead.read"),
            ("src/query/Derived", "RDF.Derived.request"),
        }, {build, charge, derive}),
        ("src/engine/TemplateProof", "fresh_answers"): ({
            supplies, batch,
            ("src/engine/TemplateProof", "TemplateDelivery.process"),
            ("src/engine/TemplateProof", "TemplateDelivery.Renamed"),
            ("src/query/Construct", "RDF.Fresh.triple"),
            ("src/query/Construct", "RDF.Fresh.facts"),
            ("src/query/Derived", "RDF.Derived.construct"),
        }, {build, charge, matching}),
        ("src/engine/TemplateProof", "observe_answers"): ({
            supplies,
            ("src/engine/ChargeProof", "DerivedBudget.BatchResult"),
            ("src/engine/TemplateProof", "TemplateDelivery.Delivered"),
            ("src/query/ConstructRead", "RDF.Fresh.row"),
            ("src/query/ConstructRead", "RDF.Fresh.pattern"),
            ("src/query/Construct", "RDF.Fresh.facts"),
        }, {build, matching}),
        ("src/engine/ConstructChainProof", "construct_answers"): ({
            batch,
            ("src/engine/ConstructChainProof", "ConstructChain.pass"),
            ("src/engine/ConstructChainProof", "ConstructChain.Observed"),
            ("src/query/ConstructChain", "RDF.Fresh.carry"),
            ("src/query/ConstructScope", "RDF.Fresh.Scoped"),
            ("src/query/ConstructScope", "RDF.Fresh.stage"),
            ("src/query/Construct", "RDF.Fresh.facts"),
            ("src/query/Derived", "RDF.Derived.construct"),
            ("src/query/Derived", "RDF.Derived.request"),
        }, {build, charge, matching, derive}),
        ("src/engine/MixedChainProof", "mixed_answers"): ({
            batch,
            ("src/engine/MixedChainProof", "MixedChain.pass"),
            ("src/engine/ConstructChainProof", "ConstructChain.Observed"),
            ("src/query/ConstructChain", "RDF.Fresh.carry"),
            ("src/query/Mixed", "RDF.Mixed.Safe"),
            ("src/query/Mixed", "RDF.Mixed.emit"),
            ("src/query/Mixed", "RDF.Mixed.reference"),
            ("src/query/Derived", "RDF.Derived.fromSelect"),
            ("src/query/Derived", "RDF.Derived.construct"),
            ("src/query/Derived", "RDF.Derived.request"),
        }, {build, charge, matching, derive}),
    }
    for key, (required, extra) in roots.items():
        edges = set()
        alone, _ = inspect_group(lean, paths, {key}, specs, edges, required | {evaluate})
        compare({key: group[key]}, alone)
        missing = extra - edges
        if missing:
            raise ValueError(f"Disconnected {key[1]}: {sorted(missing)}")
        boundaries.update((key[1], *edge) for edge in edges if edge[0] == "rust")


def inspect_batch(lean, paths, specs, group, boundaries):
    # Several S3/S4 obligations refer to one loop or the other. Require
    # the direct constraint theorem itself to reach both generated functions.
    key = "src/shacl/BatchProof", "direct_exact"
    required = {
        ("src/shacl/BatchProof", "Batch.driver"),
        ("src/shacl/BatchProof", "Batch.Correct"),
        ("src/shacl/RdfBatch", "RDF.Validation.Prepared"),
        ("src/shacl/RdfValidation", "RDF.Validation.direct"),
        ("src/shacl/RdfValidation", "RDF.Validation.report"),
        ("src/shacl/RdfValidation", "RDF.Validation.render"),
    }
    edges = set()
    alone, _ = inspect_group(lean, paths, {key}, specs, edges, required)
    compare({key: group[key]}, alone)
    needed = {("rust", "ShaclRust", f"ontokiln.shacl.{op}")
              for op in ("evaluation.solutions", "report.aggregate")}
    if needed - edges:
        raise ValueError(f"Disconnected {key[1]}: {sorted(needed - edges)}")
    boundaries.update((key[1], *edge) for edge in edges if edge[0] == "rust")


def inspect_visits(lean, paths, specs, group, boundaries):
    # Only declarations reachable from the particular root count. The
    # generated budget and report kernels are separate Rust boundaries.
    model = {("src/shacl/budget", "ShaclBudget.Memo." + name)
             for name in ("run", "enter", "leave", "finish", "save")}
    session = ("src/shacl/VisitProof", "ShaclBudget.Memo.Session")
    driver = ("src/shacl/VisitReportProof", "ShaclBudget.Memo.adapter")
    requirements = [
        (("src/shacl/VisitProof", "evaluate_exact"), model | {session},
         ("budget.evaluate",)),
        (("src/shacl/VisitReportProof", "report_exact"),
         model | {driver, session, ("src/shacl/budget", "ShaclBudget.Memo.Framed"),
                  ("src/shacl/report", "ShaclReport.expected")},
         ("budget.evaluate", "report.aggregate")),
        (("src/shacl/CachedDirectProof", "cached_direct_exact"), model | {
            driver, ("src/shacl/CachedDirectProof", "CachedDirect.handler"),
            ("src/shacl/BatchProof", "Batch.Correct"),
            ("src/shacl/RdfBatch", "RDF.Validation.Prepared"),
            ("src/shacl/RdfValidation", "RDF.Validation.direct"),
            ("src/shacl/RdfValidation", "RDF.Validation.report"),
            ("src/shacl/RdfValidation", "RDF.Validation.render"),
        }, ("budget.evaluate", "evaluation.solutions", "report.aggregate")),
    ]
    inspect_shacl_roots(lean, paths, specs, group, boundaries, requirements)


def inspect_nested(lean, paths, specs, group, boundaries):
    # Each root must itself reach the named operations. An extracted Rust
    # function is a boundary, so inspect the inner scan separately.
    model = "src/shacl/RdfNested"
    nested = {(model, "RDF.Validation.Nested." + name) for name in
              ("collect", "combine", "decideList", "invoke", "layer", "validate", "Valid")}
    bounds = ("src/shacl/RdfComposed", "RDF.Validation.Composed.Qualified.boundRows")
    qualified = {
        bounds,
        ("src/shacl/RdfComposed", "RDF.Validation.Composed.Qualified.layer"),
        (model, "RDF.Validation.Nested.qualifiedCount"),
        ("src/shacl/ComposedProof", "ComposedSource.Qualified.handler"),
        ("src/shacl/budget", "ShaclBudget.Memo.run"),
    }
    qualified_calls = ("constraints.outside", "constraints.qualifies", "constraints.scan",
                       "constraints.combine", "budget.evaluate")
    requirements = [
        (("src/shacl/ConstraintsProof", "scan_correct"),
         {(model, "RDF.Validation.Nested.collect")}, ("constraints.scan",)),
        (("src/shacl/LogicalProof", "qualifies_state"), {
            (model, "RDF.Validation.Nested.siblingDecision"),
            (model, "RDF.Validation.Nested.collect"),
        }, ("constraints.qualifies", "constraints.scan")),
        (("src/shacl/ComposedProof", "qualified_step_exact"), {
            ("src/shacl/ComposedProof", "ComposedSource.qualifiedStep"),
            ("src/shacl/RdfComposed", "RDF.Validation.Composed.conformsAt"),
            (model, "RDF.Validation.Nested.qualifiedValue"),
            (model, "RDF.Validation.Nested.siblingDecision"),
        }, ("budget.evaluate", "constraints.qualifies", "constraints.scan")),
        (("src/shacl/ComposedProof", "qualified_count_exact"), {
            (model, "RDF.Validation.Nested.qualifiedCount"),
            (model, "RDF.Validation.Nested.qualifiedValue"),
            ("src/shacl/ComposedProof", "ComposedSource.countVisits"),
            ("src/shacl/ComposedProof", "ComposedSource.handler"),
            ("src/shacl/RdfComposed", "RDF.Validation.Composed.layer"),
            ("src/shacl/budget", "ShaclBudget.Memo.run"),
        }, ("budget.evaluate", "constraints.qualifies", "constraints.scan")),
        (("src/shacl/ComposedProof", "bounds_exact"), {bounds}, ("constraints.outside",)),
        (("src/shacl/ComposedProof", "ordered_block_exact"), qualified | {
            ("src/shacl/RdfValidation", "RDF.Validation.graphSiblings"),
            ("src/shacl/RdfValidation", "RDF.Validation.orderedSiblings"),
            ("src/shacl/ComposedProof", "ComposedSource.Qualified.runBlocks"),
        }, qualified_calls),
        (("src/shacl/ComposedProof", "qualified_root_exact"), qualified, qualified_calls),
        (("src/shacl/ComposedProof", "qualified_batch_exact"),
         qualified | {("src/shacl/report", "ShaclReport.expected")},
         (*qualified_calls, "report.aggregate")),
        (("src/shacl/LogicalProof", "combine_semantics"),
         {("src/shacl/RdfValidation", "RDF.Validation.logical")}, ("constraints.combine",)),
        (("src/shacl/ValueReportProof", "aggregate_values_exact"), {
            (model, "RDF.Validation.Nested.valueRows"),
            (model, "RDF.Validation.Nested.layer"),
            ("src/shacl/ValueReportProof", "ValueReport.emit"),
            ("src/shacl/RdfBatch", "RDF.Validation.atNode"),
            ("src/shacl/report", "ShaclReport.expected"),
        }, ("budget.evaluate", "constraints.combine", "report.aggregate")),
        (("src/shacl/ComposedProof", "root_exact"), {
            ("src/shacl/RdfComposed", "RDF.Validation.Composed.layer"),
            (model, "RDF.Validation.Nested.Valid"),
            ("src/shacl/budget", "ShaclBudget.Memo.Restored"),
        }, ("budget.evaluate", "constraints.combine")),
        (("src/shacl/ComposedProof", "batch_exact"), {
            ("src/shacl/RdfComposed", "RDF.Validation.Composed.layer"),
            ("src/shacl/RdfComposed", "RDF.Validation.Composed.sequenceRows"),
            ("src/shacl/RdfComposed", "RDF.Validation.Composed.one"),
            ("src/shacl/RdfComposed", "RDF.Validation.Composed.limit"),
            ("src/shacl/ComposedProof", "ComposedSource.handler"),
            ("src/shacl/budget", "ShaclBudget.Memo.run"),
            ("src/shacl/report", "ShaclReport.expected"),
        }, ("budget.evaluate", "constraints.combine", "report.aggregate")),
        (("src/shacl/NestedProof", "nested_exact"), nested | {
            ("src/shacl/NestedProof", "NestedSource.handler"),
            ("src/shacl/NestedProof", "NestedSource.childCheck"),
            ("src/shacl/budget", "ShaclBudget.Memo.run"),
            ("src/shacl/budget", "ShaclBudget.Memo.Restored"),
        }, ("budget.evaluate", "constraints.combine")),
    ]
    inspect_shacl_roots(lean, paths, specs, group, boundaries, requirements)


def inspect_shacl_roots(lean, paths, specs, group, boundaries, requirements):
    for key, required, calls in requirements:
        edges = set()
        alone, _ = inspect_group(lean, paths, {key}, specs, edges, required)
        compare({key: group[key]}, alone)
        needed = {("rust", "ShaclRust", "ontokiln.shacl." + op) for op in calls}
        if needed - edges:
            raise ValueError(f"Disconnected {key[1]}: {sorted(needed - edges)}")
        boundaries.update((key[1], *edge) for edge in edges if edge[0] == "rust")


def compiled_evidence(entries, boundaries=None):
    lean = Path(os.environ["PACK_LEAN_BIN"]).resolve()
    project = os.getenv("PACK_AENEAS_PROJECT") or Path(os.environ["PACK_AENEAS_DIR"], "backends/lean")
    deps = subprocess.check_output([lean / "lake", "env", "printenv", "LEAN_PATH"],
                                   text=True, cwd=project).strip()
    groups = defaultdict(set)
    for module, name in keys(entries):
        groups[entries[module][1]].add((module, name))
    result, specs, premises = {}, {}, {}
    datasets = {"dataset": {}, "lifecycle": {}}
    with TemporaryDirectory() as tmp:
        # Lean resolves a shared module prefix (e.g. crates) in one directory.
        # The lifecycle proof imports modules from earlier captures.
        for capture, obligations in sorted(groups.items()):
            root = folder(capture)
            if capture == "lifecycle":
                for dep in ("wire", "rule", "compiler", "manifest", "api", "query", "lifecycle", "pack"):
                    for file in folder(dep).rglob("*.olean*"):
                        link = Path(tmp) / file.relative_to(folder(dep))
                        link.parent.mkdir(parents=True, exist_ok=True)
                        # Pack and the compiler also import several of the
                        # same models. Only identical artifacts can be shared.
                        if link.exists():
                            if not cmp(link, file, shallow=False):
                                raise ValueError(f"Inconsistent shared Lean module {file}")
                            continue
                        link.symlink_to(file.resolve())
                # Import the shared report model without the colliding ShaclRust capture.
                for file in (folder("shacl") / "src/shacl").glob("report.olean*"):
                    link = Path(tmp) / file.relative_to(folder("shacl"))
                    link.parent.mkdir(parents=True, exist_ok=True)
                    link.symlink_to(file.resolve())
                root = Path(tmp)
            paths = [root, os.environ["PACK_AENEAS_LIB"], deps]
            edges = set()
            # Dataset produces the request and the lifecycle proof consumes it.
            # Keep the shared definitions reachable on both sides. The digest
            # check in inspect_group also requires the two definitions to agree.
            required = ()
            if capture in ("dataset", "lifecycle"):
                required = [("crates/reasoner/src/v4/ScanRequest", f"DatasetRoute.{name}")
                            for name in ("request", "admitted")]
            group, counts = inspect_group(lean / "lean", paths, obligations, specs, edges, required,
                                          datasets.get(capture))
            if boundaries is not None:
                boundaries.update((capture, *edge) for edge in edges)
                if capture == "lifecycle":
                    inspect_deliveries(lean / "lean", paths, specs, group, boundaries)
                if capture == "shacl":
                    inspect_batch(lean / "lean", paths, specs, group, boundaries)
                    inspect_visits(lean / "lean", paths, specs, group, boundaries)
                    inspect_nested(lean / "lean", paths, specs, group, boundaries)
            result.update(group)
            premises.update(counts)
    compare_dataset(datasets["dataset"], datasets["lifecycle"])
    check_pulls(lean / "lean", deps, groups["lifecycle"], result, specs, datasets["lifecycle"])
    return result, specs, premises


def compare(expected, actual):
    changed = [key for key in expected.keys() | actual.keys() if expected.get(key) != actual.get(key)]
    if changed:
        raise ValueError(f"Lean theorem name or proposition changed: {sorted(changed)}")
