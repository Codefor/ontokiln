"""Compare the compiled public Engine surface with independently checked routes."""
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

REGISTRY = "scripts/engine-api.txt"
ROUTES = {"prepare", "load", "save", "query", "derived", "validate"}


def registry(text, ids, previous=""):
    methods = {}
    for row in text.splitlines():
        if not row.strip() or row.startswith("#"):
            continue
        name, contract, route = row.split()
        if (not re.fullmatch(r"[a-z][a-z0-9_]*", name) or name in methods
                or contract not in ids or route not in ROUTES):
            raise ValueError(f"Invalid Engine registration {row}")
        methods[name] = contract, route
    if previous:
        for name, record in registry(previous, ids).items():
            if methods.get(name) != record:
                raise ValueError(f"Removed or reassigned Engine method {name}")
    if not methods:
        raise ValueError("Empty Engine registry")
    return methods


def public_methods(doc):
    """Use rustdoc's resolved inherent impls, including impls outside engine.rs."""
    owners = [key for key, item in doc["paths"].items()
              if item["crate_id"] == 0 and item["kind"] == "struct"
              and item["path"] == ["ontokiln", "engine", "OntologyEngine"]]
    if len(owners) != 1:
        raise ValueError("Expected one public OntologyEngine")
    index = doc["index"]
    owner = index[owners[0]]
    if owner["visibility"] != "public":
        raise ValueError("OntologyEngine is no longer public")
    methods = set()
    for impl_id in owner["inner"]["struct"]["impls"]:
        impl = index[str(impl_id)]["inner"]["impl"]
        if impl["trait"] is not None:
            continue
        for key in impl["items"]:
            item = index[str(key)]
            if item["visibility"] != "public" or "function" not in item["inner"]:
                continue
            name = item["name"]
            if name in methods:
                raise ValueError(f"Ambiguous public Engine method {name}")
            methods.add(name)
    return methods


def compare(methods, doc):
    names = public_methods(doc)
    if names != methods.keys():
        raise ValueError(f"Review Engine method registration {sorted(names ^ methods.keys())}")


def audit(methods):
    # Same pinned nightly as the production captures. Keep rustdoc outputs
    # separate from Charon and never fall back to source-text matching.
    target = Path("target/engine-doc")
    doc = target / "doc/ontokiln.json"
    doc.unlink(missing_ok=True)
    subprocess.run(["cargo", "+nightly-2026-11-25", "rustdoc", "--locked", "--lib",
                    "--target-dir", target, "--", "-Z", "unstable-options",
                    "--document-hidden-items", "--output-format", "json"], check=True)
    compare(methods, json.loads(doc.read_text()))
    # A new row alone must not qualify an unobserved entry. Removing each
    # method from the AST must falsify its own registered Lean route.
    with TemporaryDirectory() as tmp:
        for name, (_, route) in sorted(methods.items()):
            env = dict(os.environ, EXPECTED_ROUTE=route, CORE_PROOF_OUT=str(Path(tmp, name)))
            result = subprocess.run(["scripts/check-lean-api.sh", name], env=env,
                                    stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            if result.returncode != 41:
                raise ValueError(f"Expected {route} rejection without {name}\n{result.stdout}")
            print(f"Rejected missing Engine method {name} on {route}", flush=True)
