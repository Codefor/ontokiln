"""Ground SHACL Core results, compared as multisets against W3C and pySHACL."""

import hashlib
import json
import subprocess
import tempfile
from collections import Counter
from pathlib import Path
from unittest.mock import patch

import pyshacl
import rdflib
from rdflib import BNode, Graph, Literal, Namespace, RDF, RDFS, SH, URIRef, XSD

from cli import run
from rdf import MF, fixture


SHT = Namespace("http://www.w3.org/ns/shacl-test#")
# These reports refer to blank nodes in the input. Their comparison would
# require a shared bijection between result, data and shapes graphs.
ANONYMOUS = {
    "node/class-002", "node/datatype-001", "node/maxExclusive-001",
    "node/maxInclusive-001", "node/maxLength-001", "node/minExclusive-001",
    "node/minLength-001", "node/pattern-001", "property/and-001", "property/nodeKind-001",
}


def cases(root):
    core = root / "data-shapes-test-suite/tests/core"
    omitted = set()
    for group, count in (("node", 32), ("property", 38), ("targets", 7)):
        path = core / group / "manifest.ttl"
        manifest = Graph().parse(path)
        files = sorted(manifest.objects(URIRef(path.as_uri()), MF.include))
        assert len(files) == len(set(files)) == count, group
        for item in files:
            path = fixture(core / group, item)
            name = f"{group}/{path.stem}"
            if name in ANONYMOUS:
                omitted.add(name)
            else:
                yield path
    assert omitted == ANONYMOUS
    yield core / "misc/deactivated-001.ttl"


def results(graph, report):
    assert report is not None
    assert (report, RDF.type, SH.ValidationReport) in graph
    rows = Counter()
    for row in graph.objects(report, SH.result):
        assert (row, RDF.type, SH.ValidationResult) in graph
        assert graph.value(row, SH.resultSeverity, any=False) == SH.Violation
        focus, path, value, shape, component = (
            graph.value(row, field, any=False)
            for field in (SH.focusNode, SH.resultPath, SH.value, SH.sourceShape,
                          SH.sourceConstraintComponent)
        )
        assert isinstance(focus, (Literal, URIRef)) and not isinstance(value, BNode)
        assert path is None or isinstance(path, URIRef)
        assert isinstance(shape, URIRef) and isinstance(component, URIRef)
        rows[focus, path, value, shape, component] += 1
    assert graph.value(report, SH.conforms, any=False) == Literal(not rows)
    return rows


def targets(data, shapes):
    """Enumerate only Core targets, including implicit class targets."""
    pairs = set(shapes.subject_objects(SH.targetNode))
    classes = set(shapes.subject_objects(SH.targetClass))
    for kind in (SH.NodeShape, SH.PropertyShape):
        classes.update((s, s) for s in shapes.subjects(RDF.type, kind)
                       if (s, RDF.type, RDFS.Class) in shapes)
    for shape, cls in classes:
        pairs.update((shape, s) for s in data.subjects(RDF.type / (RDFS.subClassOf * "*"), cls))
    for shape, prop in shapes.subject_objects(SH.targetSubjectsOf):
        pairs.update((shape, s) for s in data.subjects(prop))
    for shape, prop in shapes.subject_objects(SH.targetObjectsOf):
        pairs.update((shape, o) for o in data.objects(None, prop))
    return Counter((str(s), spelling(n)) for s, n in pairs)


def spelling(term):
    if isinstance(term, Literal) and term.language:
        return Literal(str(term), lang=term.language.lower()).n3()
    if isinstance(term, Literal) and term.datatype == XSD.string:
        return Literal(str(term)).n3()
    return term.n3() if term is not None else None


def compare(answer, rows, expected_targets):
    report = answer["report"]
    assert answer["conforms"] is report["conforms"] is (not rows)
    assert type(answer["violations"]) is int
    assert isinstance(report["violations"], list)
    assert answer["violations"] == len(report["violations"]) == rows.total(), (
        "expected", rows.total(), "reported", answer["violations"], report["violations"])
    expected = Counter()
    for (focus, path, value, shape, component), count in rows.items():
        expected[spelling(focus), spelling(path), spelling(value), str(shape), str(component)] += count
    actual = Counter()
    for row in report["violations"]:
        assert ("value_term" in row) == ("value" in row)
        assert "value_term" not in row or isinstance(row["value_term"], str)
        assert row["source_shape"] == row["shape_ref"]
        actual[row["focus_term"], row["path"], row.get("value_term"),
               row["source_shape"], row["source_constraint_component"]] += 1
    assert actual == expected, (expected - actual, actual - expected)
    coverage = report["coverage"]
    assert len({group["shape"] for group in coverage}) == answer["checked_shapes"] == len(coverage)
    assert report["target_count"] == expected_targets.total()
    actual_targets = Counter()
    for group in coverage:
        assert group["target_count"] == len(group["focus_nodes"])
        actual_targets.update((group["shape"], node) for node in group["focus_nodes"])
    assert actual_targets == expected_targets, (expected_targets - actual_targets,
                                                actual_targets - expected_targets)


def build(binary, work, source):
    manifest = work / "input.json"
    manifest.write_text(json.dumps([{
        "document_id": source.name, "path": str(source), "format": "turtle",
        "base_iri": source.as_uri(), "expected_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    }]))
    info = run(binary, "build", "--sources", manifest, "--pack", work / "p",
               "--profile", "no-rules-v1")
    assert info["fixpoint_reached"] is True and info["inferred_facts"] == 0


def check_case(binary, path, work):
    # Preserve ill-typed literals such as "none"^^xsd:boolean. pySHACL changes
    # RDFLib's process-wide normalization flag when loading its shapes.
    with patch.object(rdflib, "NORMALIZE_LITERALS", False):
        graph = Graph().parse(path)
        entry, = graph.items(graph.value(URIRef(path.as_uri()), MF.entries, any=False))
        assert (entry, RDF.type, SHT.Validate) in graph
        assert graph.value(entry, MF.status, any=False) == SHT.approved
        action = graph.value(entry, MF.action, any=False)
        assert action is not None
        source = fixture(path.parent, graph.value(action, SHT.dataGraph, any=False))
        schema = fixture(path.parent, graph.value(action, SHT.shapesGraph, any=False))
        expected = results(graph, graph.value(entry, MF.result, any=False))
        data = graph if source == path else Graph().parse(source)
        shapes = Graph().parse(schema)
        expected_targets = targets(data, shapes)
        # In combined W3C files the expected report and a legacy sh:nodeShape
        # data annotation are outside the supported Shapes vocabulary. Keep
        # the entire data graph and let pySHACL load the original Shapes file.
        for kind in (SH.ValidationReport, SH.ValidationResult):
            for subject in list(shapes.subjects(RDF.type, kind)):
                shapes.remove((subject, None, None))
        shapes.remove((None, URIRef(str(SH) + "nodeShape"), None))
        external = work / "shapes.nt"
        shapes.serialize(external, format="nt", encoding="utf-8")
        conforms, report, _ = pyshacl.validate(data, shacl_graph=str(schema), inference="none")
        assert isinstance(report, Graph) and conforms is (not expected)
        root, = report.subjects(RDF.type, SH.ValidationReport)
        reference = results(report, root)
        assert reference == expected, ("pySHACL", expected - reference, reference - expected)
    build(binary, work, source)
    answer = run(binary, "validate", "--pack", work / "p", "--shapes", external)
    compare(answer, expected, expected_targets)
    return expected.total()


def late_failure(binary, work):
    # a already violates the minimum when z's qualified value fails to evaluate.
    source = work / "data.ttl"
    source.write_text("<urn:z> <urn:p> <urn:b> .")
    build(binary, work, source)
    shapes = work / "shapes.ttl"
    args = ["validate", "--pack", work / "p", "--shapes", shapes]
    for trigger in ("false", "true"):
        shapes.write_text(f"""
            @prefix sh: <http://www.w3.org/ns/shacl#> .
            <urn:P> a sh:PropertyShape ; sh:targetNode <urn:a>, <urn:z> ;
              sh:path <urn:p> ; sh:qualifiedMinCount 1 ; sh:qualifiedValueShape <urn:C> .
            <urn:C> sh:sparql [ sh:select "SELECT $this (true AS ?failure) WHERE {{ FILTER({trigger}) }}" ] .
        """)
        if trigger == "false":
            expected = Counter({(URIRef("urn:a"), URIRef("urn:p"), None, URIRef("urn:P"),
                                 SH.QualifiedMinCountConstraintComponent): 1})
            answer = run(binary, *args)
            foci = Counter([("urn:P", "<urn:a>"), ("urn:P", "<urn:z>")])
            compare(answer, expected, foci)
            # A wrong RDF term with identical display text and total must fail.
            answer["report"]["violations"][0]["focus_term"] = '"urn:a"'
            try:
                compare(answer, expected, foci)
            except AssertionError:
                pass
            else:
                raise AssertionError("accepted a literal in place of the focus IRI")
        else:
            failure = subprocess.run([binary, *args], capture_output=True, text=True, timeout=30)
            assert failure.returncode == 1 and "failure=true" in failure.stderr, failure
            assert not failure.stdout, "a partially evaluated report escaped"


def check(binary: Path, root: Path):
    counts = []
    for path in cases(root):
        with tempfile.TemporaryDirectory() as tmp:
            try:
                counts.append(check_case(binary, path, Path(tmp)))
            except Exception as error:
                raise AssertionError(f"SHACL Core {path.parent.name}/{path.name}: {error}") from error
    assert (len(counts), sum(counts), counts.count(0)) == (68, 116, 3)
    with tempfile.TemporaryDirectory() as tmp:
        late_failure(binary, Path(tmp))
    print(f"SHACL / W3C + pySHACL: {len(counts)} cases, {sum(counts)} results, late failure rejected")
