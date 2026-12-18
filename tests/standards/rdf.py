"""W3C RDF 1.1 syntax and evaluation manifests for all four build formats."""

import hashlib
import json
import struct
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
from unittest.mock import patch

import rdflib
from rdflib import BNode, Dataset, Graph, Literal, Namespace, RDF, URIRef
from rdflib.compare import isomorphic

from cli import run


MF = Namespace("http://www.w3.org/2001/sw/DataAccess/tests/test-manifest#")
RDFT = Namespace("http://www.w3.org/ns/rdftest#")
KINDS = ("PositiveSyntax", "NegativeSyntax", "Eval")
# Counts in KINDS order. check.py pins the identity of the entire archive.
SUITES = {
    "n-triples": ("NTriples", (41, 29, 0)),
    "n-quads": ("NQuads", (53, 34, 0)),
    "turtle": ("Turtle", (74, 94, 145)),
    "trig": ("Trig", (99, 115, 143)),
}


def asserted_nquads(pack: Path, expected_rows: int) -> bytes:
    """Read only the dictionary, rows and assertion bits in docs/pack-v4-contract.md.

    The SPARQL default union loses physical graph membership. For example,
    trig-subm-14 repeats only some of the named graph's triples in the default graph.
    """
    raw = pack.read_bytes()
    body = raw[52:]
    header = struct.unpack_from("<8sIQ32s", raw)
    if header != (b"ONTOKILN", 4, len(body), hashlib.sha256(body).digest()):
        raise ValueError("invalid Pack v4 header or digest")
    terms, rows, _, size, _ = struct.unpack_from("<5Q", body)
    if rows != expected_rows:
        raise ValueError("no-rules Pack row count disagrees with build")
    start = 40 + 8 * (terms + 1)
    quads = start + size
    bits = quads + 16 * rows
    if bits + (rows + 7) // 8 > len(body):
        raise ValueError("truncated Pack v4 rows")
    offsets = struct.unpack_from(f"<{terms + 1}Q", body, 40)
    if offsets[0] or offsets[-1] != size or any(a >= b for a, b in zip(offsets, offsets[1:])):
        raise ValueError("invalid Pack v4 dictionary offsets")
    words = [body[start + a:start + b] for a, b in zip(offsets, offsets[1:])]
    lines = []
    for i, (g, s, p, o) in enumerate(struct.iter_unpack("<4I", body[quads:bits])):
        if not body[bits + i // 8] & (1 << (i % 8)):
            raise ValueError("unasserted row in no-rules Pack")
        graph = b"" if g == 0xFFFFFFFF else words[g]
        lines.append(b" ".join((words[s], words[p], words[o], graph, b".\n")))
    return b"".join(lines)


def comparison_graph(data: bytes) -> Graph:
    # One node per quad lets RDFLib check a *single* blank-node bijection across
    # all graphs, including graph labels. N-Triples is the default-graph subset.
    dataset = Dataset()
    dataset.parse(data=data, format="nquads")
    graph = Graph()
    for s, p, o, name in dataset.quads():
        row = BNode()
        if isinstance(o, Literal) and o.language:
            o = Literal(str(o), lang=o.language.lower())
        graph.add((row, RDF.subject, s))
        graph.add((row, RDF.predicate, p))
        graph.add((row, RDF.object, o))
        if name != dataset.default_context.identifier:
            graph.add((row, URIRef("urn:graph"), name))
    return graph


def fixture(directory: Path, iri: URIRef) -> Path:
    path = directory / Path(str(iri)).name
    if iri != URIRef(path.as_uri()) or not path.is_file():
        raise ValueError(f"invalid local RDF test fixture {iri}")
    return path


def check_case(binary, directory, manifest, test, kind, syntax, base):
    action = fixture(directory, manifest.value(test, MF.action, any=False))
    expected = manifest.value(test, MF.result, any=False)
    if (kind == "Eval") != (expected is not None):
        raise ValueError("inconsistent mf:result")
    with tempfile.TemporaryDirectory() as tmp:
        sources = Path(tmp) / "sources.json"
        pack = Path(tmp) / "result.pack"
        sources.write_text(json.dumps([{
            "document_id": action.name,
            "path": str(action),
            "format": syntax.lower(),
            "base_iri": str(base) + action.name if base else None,
            "expected_sha256": hashlib.sha256(action.read_bytes()).hexdigest(),
        }]))
        args = ["build", "--profile", "no-rules-v1", "--sources", sources, "--pack", pack]
        if kind == "NegativeSyntax":
            result = subprocess.run([binary, *args], capture_output=True, text=True, timeout=30)
            error = f"Error: parse RDF document {action.name}\n\nCaused by:\n    Parser error"
            if (result.returncode != 1 or not result.stderr.startswith(error)
                    or result.stdout or pack.exists()):
                raise AssertionError(f"expected syntax rejection with no Pack, got {result}")
            return
        receipt = run(binary, *args)
        if receipt["fixpoint_reached"] is not True or receipt["inferred_facts"] != 0:
            raise AssertionError(f"incomplete build: {receipt}")
        actual = asserted_nquads(pack, receipt["explicit_facts"])
        if kind == "Eval":
            oracle = fixture(directory, expected)
            if not isomorphic(comparison_graph(oracle.read_bytes()), comparison_graph(actual)):
                raise AssertionError(f"expected {oracle.name}, got asserted N-Quads {actual!r}")


def check(binary: Path, root: Path):
    for folder, (syntax, counts) in SUITES.items():
        directory = root.resolve() / "rdf/rdf11" / f"rdf-{folder}"
        path = directory / "manifest.ttl"
        manifest = Graph().parse(path)
        subject = URIRef(path.as_uri())
        base = manifest.value(subject, MF.assumedTestBase, any=False)
        entries = list(manifest.items(manifest.value(subject, MF.entries, any=False)))
        if len(entries) != len(set(entries)) or set(entries) != set(manifest.subjects(MF.action)):
            raise ValueError(f"missing or duplicate RDF tests in {path}")
        types = {RDFT[f"Test{syntax}{kind}"]: kind for kind in KINDS}
        passed = Counter()
        # Keep numeric lexical forms such as "+1" distinct from "1".
        with patch.object(rdflib, "NORMALIZE_LITERALS", False):
            for test in entries:
                try:
                    kind = types[manifest.value(test, RDF.type, any=False)]
                    check_case(binary, directory, manifest, test, kind, syntax, base)
                except Exception as error:
                    raise AssertionError(f"{test}: {error}") from error
                passed[kind] += 1
        if tuple(passed[kind] for kind in KINDS) != counts:
            raise AssertionError(f"incomplete {folder} manifest: {passed}")
        print(f"RDF 1.1 {folder}: {dict(passed)}")
