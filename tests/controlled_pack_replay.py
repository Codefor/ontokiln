"""Independent graph traversal oracle for ordinary and controlled Pack readers."""
import argparse
from collections import Counter, defaultdict
import hashlib
from itertools import product
import json
from pathlib import Path
import subprocess
import tempfile


def iri(i):
    return f"urn:v{i:02}"


def edges(graph):
    # Include a cycle, a self-loop, alternative paths and isolated nodes.
    return {(i, j) for i, j in product(range(11), repeat=2)
            if (7*i + 31*j + 11*graph + i*j) % 23 < 3} | {(0, 1), (1, 2), (2, 0), (7, 7)}


def document(graph):
    facts = [f"<{iri(s)}> <urn:p> <{iri(o)}> ." for s, o in sorted(edges(graph))]
    for i in range(11):
        facts.append(f"<{iri(i)}> <urn:num> {i} .")
        if i % 4:
            label = "A" if i % 2 else "B"
            facts.append(f'<{iri(i)}> <urn:name> "{label}"@fr .')
    return f"GRAPH <urn:g{graph}> {{\n" + "\n".join(facts) + "\n}"


def expected(graph, start, inverse, star):
    adjacent = defaultdict(set)
    for s, o in edges(graph):
        if inverse:
            s, o = o, s
        adjacent[s].add(o)
    seen = {start} if star else set()
    stack = list(adjacent[start])
    while stack:
        v = stack.pop()
        if v not in seen:
            seen.add(v)
            stack.extend(adjacent[v] - seen)
    rows = []
    for i in sorted(seen):
        row = {"node": {"type": "uri", "value": iri(i)}}
        if i % 4:
            row["label"] = {"type": "literal", "value": "A" if i % 2 else "B", "xml:lang": "fr"}
        rows.extend([row, row])
    return {"head": {"vars": ["node", "label"]}, "results": {"bindings": rows}}


def run(binary, *args, code=0):
    r = subprocess.run([binary, *args], capture_output=True, timeout=30)
    if r.returncode != code:
        raise AssertionError((binary, args, r.returncode, r.stderr[:500]))
    return r


def replay(root, writer, reader):
    sources = root / "data"
    sources.mkdir()
    pack, query = root / "base.pack", root / "case.rq"
    (sources / "graph.trig").write_text("\n".join(document(g) for g in range(5)))
    run(writer, "build", "--sources", sources, "--profile", "no-rules-v1", "--pack", pack)
    counts = Counter()
    for g, start, inverse, star in product(range(5), (0, 3, 7, 10), (False, True), (False, True)):
        rel = ("^" if inverse else "") + "<urn:p>" + ("*" if star else "+")
        text = f"""SELECT ?node ?label WHERE {{
            VALUES ?dup {{ 1 2 }}
            GRAPH <urn:g{g}> {{ <{iri(start)}> {rel} ?node }}
            LATERAL {{ OPTIONAL {{ GRAPH <urn:g{g}> {{ ?node <urn:name> ?label }} }} }}
        }} ORDER BY ?node ?dup"""
        query.write_text(text)
        want = expected(g, start, inverse, star)
        counts["rows"] += len(want["results"]["bindings"])
        args = ("query", "--pack", pack, "--query", query)
        for binary, mode, flags in [(writer, "writer", []), (reader, "ordinary", []),
                                    (reader, "controlled", ["--analyze"])]:
            result = run(binary, *args, *flags)
            if json.loads(result.stdout) != want:
                raise AssertionError((mode, text, want, result.stdout))
            counts[mode] += 1
        report = json.loads(result.stderr)
        if report["status"] != "complete":
            raise AssertionError(report)
        for meter, op in [("path_steps", "path"), ("sort_comparisons", "sort"),
                          ("plan_rows", "plan"), ("join_candidates", "join"),
                          ("peak_buffered_rows", "buffer")]:
            if n := report[meter]:
                flag = "--max-" + meter.removeprefix("peak_").replace("_", "-")
                stopped = run(reader, *args, flag, str(n - 1), code=2)
                detail = json.loads(stopped.stderr)
                if (stopped.stdout or detail["status"] != op + "_budget_exceeded"
                        or detail[meter] != n - 1):
                    raise AssertionError((text, meter, detail, stopped.stdout))
                counts[op + "_stopped"] += 1
    if not all(counts[op + "_stopped"] for op in ("path", "plan", "join", "sort", "buffer")):
        raise AssertionError(counts)
    return {"pack_sha256": hashlib.sha256(pack.read_bytes()).hexdigest(), "counts": counts}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--writer", type=Path, required=True)
    parser.add_argument("--reader", type=Path, required=True)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(replay(Path(directory), options.writer, options.reader), indent=2))
