"""Cross real Pack v4 CLI writers and readers. No repository access required."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile


DATA = """@prefix : <urn:> .
:a :edge :b, :c ; a :Dog .
:b :edge :d ; :name "B"@fr .
:c :name "B"@fr .
:Dog <http://www.w3.org/2000/01/rdf-schema#subClassOf> :Animal .
:g { :a :edge :b . }
"""
ROW = {"name": {"type": "literal", "value": "B", "xml:lang": "fr"}}
SELECT = """PREFIX : <urn:>
SELECT ?name WHERE { :a :edge+ ?x . OPTIONAL { ?x :name ?name } } ORDER BY ?x"""
SHAPES = """@prefix sh: <http://www.w3.org/ns/shacl#> .
<urn:S> a sh:NodeShape ; sh:targetClass <urn:Animal> ;
 sh:property <urn:P> .
<urn:P> sh:path <urn:edge> ; sh:minCount 3 .
"""


def run(binary, *args):
    result = subprocess.run([binary, *args], capture_output=True, text=True, timeout=60)
    if result.returncode:
        raise ValueError(result.stderr.strip() or f"CLI exit {result.returncode}")
    return json.loads(result.stdout)


def check(binary, pack, root):
    def query(text, view):
        path = root / "query.rq"
        path.write_text(text, encoding="utf8")
        return run(binary, "query", "--pack", pack, "--query", path, "--view", view)

    for view in ("asserted", "inferred", "closure"):
        for ask, expected in [
            ("ASK { <urn:a> a <urn:Animal> }", view != "asserted"),
            ("ASK { GRAPH <urn:g> { <urn:a> <urn:edge> <urn:b> } }", view != "inferred"),
        ]:
            if query(ask, view).get("boolean") is not expected:
                raise ValueError(f"wrong {view} answer for {ask}")
    answer = query(SELECT, "closure")
    if answer != {"head": {"vars": ["name"]}, "results": {"bindings": [ROW, ROW, {}]}}:
        raise ValueError(f"unexpected solution sequence {answer}")
    report = run(binary, "validate", "--pack", pack, "--shapes", root / "shapes.ttl")
    if (report["conforms"] is not False or report["violations"] != 1
            or report["report"]["target_count"] != 1
            or report["report"]["violations"][0]["focus_node"] != "urn:a"):
        raise ValueError(f"wrong validation result {report}")


def matrix(binaries, root):
    data = root / "data"
    data.mkdir()
    (data / "graph.trig").write_text(DATA, encoding="utf8")
    (root / "shapes.ttl").write_text(SHAPES, encoding="utf8")
    results = []
    for number, (writer, binary) in enumerate(binaries.items()):
        pack = root / f"{number}.pack"
        stats = run(binary, "build", "--sources", data, "--pack", pack,
                    "--profile", "rdfs-supported-v1")
        if (stats["explicit_facts"], stats["inferred_facts"], stats["quads"]) != (8, 1, 9):
            raise ValueError(f"wrong closure from {writer}: {stats}")
        digest = hashlib.sha256(pack.read_bytes()).hexdigest()
        for reader, executable in binaries.items():
            row = dict(writer=writer, reader=reader, sha256=digest)
            try:
                check(executable, pack, root)
                row["status"] = "pass"
            except (ValueError, KeyError, IndexError, subprocess.TimeoutExpired) as error:
                row.update(status="fail", error=str(error))
            results.append(row)
    return results


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, action="append", metavar="LABEL=PATH")
    args = parser.parse_args()
    binaries = {}
    for item in args.binary:
        label, _, path = item.partition("=")
        if not label or label in binaries or not Path(path).is_file():
            parser.error("each binary needs a unique label and an existing executable")
        binaries[label] = Path(path).resolve()
    with tempfile.TemporaryDirectory() as directory:
        results = matrix(binaries, Path(directory))
    print(json.dumps(results, indent=2))
    if any(row["status"] != "pass" for row in results):
        raise SystemExit(1)
