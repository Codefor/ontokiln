"""DAWG-approved SELECT/ASK tests on a single default Turtle graph."""

import json
import re
import shutil
import subprocess
import tempfile
import xml.etree.ElementTree as ET
from collections import Counter
from copy import deepcopy
from decimal import Decimal
from pathlib import Path
from urllib.parse import unquote, urlsplit

from rdflib import Graph, Namespace, RDF, URIRef, XSD

from cli import run


MF = Namespace("http://www.w3.org/2001/sw/DataAccess/tests/test-manifest#")
QT = Namespace("http://www.w3.org/2001/sw/DataAccess/tests/test-query#")
DAWG = Namespace("http://www.w3.org/2001/sw/DataAccess/tests/test-dawg#")
SRX = "{http://www.w3.org/2005/sparql-results#}"
RDFLIB_DIFFERENCES = {"agg-err-01", "projexp03", "pp37"}
SUITES = {
    "sparql10/ask": 4,
    "sparql10/algebra": 13,
    "sparql11/aggregates": 22,
    "sparql11/bind": 10,
    "sparql11/bindings": 10,
    "sparql11/exists": 4,
    "sparql11/grouping": 4,
    "sparql11/negation": 11,
    "sparql11/project-expression": 7,
    "sparql11/property-path": 20,
}


def cases(directory: Path):
    manifest = directory / "manifest.ttl"
    graph = Graph().parse(manifest)

    def local(subject, predicate, suffix):
        iri, = graph.objects(subject, predicate)
        path = Path(unquote(urlsplit(iri).path))
        assert path.parent == directory and path.suffix == suffix and iri == URIRef(path.as_uri())
        return path

    entries, = graph.objects(URIRef(manifest.as_uri()), MF.entries)
    for case in graph.items(entries):
        if (case, RDF.type, MF.QueryEvaluationTest) not in graph:
            continue
        if (case, DAWG.approval, DAWG.Approved) not in graph:
            continue
        action, = graph.objects(case, MF.action)
        if (action, QT.graphData, None) in graph:
            # join-combo-2, exists03, pp06/07/34/35 require named graphs.
            continue
        yield (urlsplit(case).fragment, local(action, QT.data, ".ttl"),
               local(action, QT.query, ".rq"), local(case, MF.result, ".srx"))


def official(path: Path):
    """Read the W3C result XML independently of both query engines."""
    root = ET.parse(path).getroot()
    boolean = root.findtext(SRX + "boolean")
    if boolean is not None:
        assert boolean.strip() in ("true", "false")
        return {"head": {}, "boolean": boolean.strip() == "true"}
    columns = [v.attrib["name"] for v in root.find(SRX + "head")]
    rows = []
    for result in root.find(SRX + "results"):
        row = {}
        for binding in result:
            term, = binding
            name = binding.attrib["name"]
            assert name not in row and term.tag in (SRX + "uri", SRX + "literal")
            row[name] = {"type": term.tag.removeprefix(SRX), "value": term.text or "", **term.attrib}
        rows.append(row)
    return {"head": {"vars": columns}, "results": {"bindings": rows}}


def answer(result, query, aggregates):
    if "boolean" in result:
        assert set(result) == {"head", "boolean"} and result["head"] == {}
        assert isinstance(result["boolean"], bool)
        return result["boolean"]

    def term(value):
        assert isinstance(value["value"], str)
        # Only decimal/double aggregate results permit alternate numeric spellings.
        # Keep the datatype and compare exact values, with no float tolerance.
        datatype = value.get("datatype")
        if aggregates and datatype in (str(XSD.decimal), str(XSD.double)):
            exponent = r"(?:[Ee][+-]?[0-9]+)?" if datatype == str(XSD.double) else ""
            assert re.fullmatch(r"[+-]?(?:[0-9]+(?:\.[0-9]*)?|\.[0-9]+)" + exponent, value["value"])
            value = value | {"value": Decimal(value["value"])}
        return tuple(sorted(value.items()))

    columns = result["head"]["vars"]
    assert isinstance(columns, list) and len(columns) == len(set(columns))
    # Only an outer SELECT * leaves column order unspecified (inline2 nests one).
    if re.search(r"\bSELECT\s+(\S)", query, re.I)[1] == "*":
        columns = sorted(columns)
    rows = []
    bindings = result["results"]["bindings"]
    assert isinstance(bindings, list)
    for row in bindings:
        assert row.keys() <= set(columns)
        rows.append(tuple(term(row[c]) if c in row else None for c in columns))
    # The seven ORDER BY queries in these manifests have deterministic order.
    return columns, rows if re.search(r"\bORDER\s+BY\b", query, re.I) else Counter(rows)


def rdflib_expected(case, expected):
    """Pin three RDFLib 7.1.4 defects. Any other difference or a fix needs review."""
    if case not in RDFLIB_DIFFERENCES:
        return expected
    changed = deepcopy(expected)
    rows = changed["results"]["bindings"]
    if case == "agg-err-01":  # AVG ignores the invalid input instead of leaving ?avg unbound.
        row, = [r for r in rows if r["g"]["value"] == "http://example.com/data/#y"]
        row["avg"] = {"type": "literal", "datatype": str(XSD.decimal),
                      "value": "2.666666666666666666666666667"}
    elif case == "projexp03":  # Multiplication of integers yields a decimal.
        rows[0]["twice"]["datatype"] = str(XSD.decimal)
    else:  # The nested zero-or-more path repeats its start node.
        rows.insert(0, {"X": {"type": "uri", "value": "http://example.org/A0"}})
    return changed


def check(binary: Path, root: Path):
    divergences = set()
    for suite, count in SUITES.items():
        tests = list(cases(root / "sparql" / suite))
        assert len({case for case, *_ in tests}) == len(tests) == count, suite
        for case, data, request, result in tests:
            name = f"{suite}/{case}"
            query = request.read_text(encoding="utf-8")
            assert not re.search(r"\b(SERVICE|FROM)\b", query, re.I), name
            expected = official(result)
            aggregates = suite == "sparql11/aggregates"
            want = answer(expected, query, aggregates)
            with tempfile.TemporaryDirectory() as directory:
                sources = Path(directory) / "sources"
                sources.mkdir()
                shutil.copyfile(data, sources / data.name)
                pack = Path(directory) / "pack"
                receipt = run(binary, "build", "--profile", "no-rules-v1",
                              "--sources", sources, "--pack", pack)
                assert receipt["fixpoint_reached"] is True and receipt["inferred_facts"] == 0, name
                command = ["query", "--pack", pack, "--view", "asserted", "--query", request]
                got = run(binary, *command)
                # Replay the same bytes with operator checks and timing enabled.
                # Both entry points must match the independent SRX oracle.
                replay = subprocess.run([binary, *command, "--analyze"], check=True,
                                        capture_output=True, timeout=30)
                report = json.loads(replay.stderr)
                assert report["status"] == "complete" and report["explanation"]["plan"], name
            for mode, raw in [("OntoKiln", got), ("controlled", json.loads(replay.stdout))]:
                actual = answer(raw, query, aggregates)
                assert actual == want, (name, mode, actual, want)

            reference = Graph().parse(data).query(query)
            actual = answer(json.loads(reference.serialize(format="json")), query, aggregates)
            baseline = answer(rdflib_expected(case, expected), query, aggregates)
            assert actual == baseline, (name, "RDFLib", actual, baseline)
            if actual != want:
                divergences.add(case)
    assert divergences == RDFLIB_DIFFERENCES, divergences
    total = sum(SUITES.values())
    print(f"W3C SPARQL: OntoKiln {total}/{total}, controlled {total}/{total}, RDFLib {total - len(divergences)}/{total}, "
          f"known RDFLib differences {sorted(divergences)}")
