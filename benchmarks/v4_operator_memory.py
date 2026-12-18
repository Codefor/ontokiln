"""Linux CLI peak RSS on a common Pack. Run on a quiet host with Release builds."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time


def run(binary, args, code=0):
    # wait4 attributes the high water mark to this process only. Keep large
    # coverage reports out of the pipe so a child cannot block on its writer.
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.monotonic()
        with subprocess.Popen([binary, *args], stdout=out, stderr=err) as proc:
            while True:
                pid, status, usage = os.wait4(proc.pid, os.WNOHANG)
                if pid:
                    proc.returncode = os.waitstatus_to_exitcode(status)
                    break
                if time.monotonic() - start > 300:
                    proc.kill()
                    raise TimeoutError(args)
                time.sleep(0.002)
        ms = 1000 * (time.monotonic() - start)
        out.seek(0)
        err.seek(0)
        if proc.returncode != code:
            raise AssertionError((args, proc.returncode, err.read(500)))
        return {"peak_rss_kib": usage.ru_maxrss, "wall_ms": ms}, out.read(), err.read()


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def setup(root, binary, nodes, width):
    sources = root / "data"
    sources.mkdir()
    with (sources / "data.nt").open("w") as f:
        for i in range(nodes):
            amount = 100 if i == 0 else i % 100
            f.write(f'<urn:n{i}> <urn:amount> "{amount}"^^<http://www.w3.org/2001/XMLSchema#integer> .\n')
            f.write(f"<urn:n{i}> <urn:link> <urn:n{(i+1) % nodes}> .\n")
    (root / "roots.ttl").write_text("""
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:S> a sh:NodeShape; sh:targetSubjectsOf <urn:amount>;
          sh:property <urn:P>, <urn:L> .""")
    (root / "checks.ttl").write_text("""
        @prefix sh: <http://www.w3.org/ns/shacl#> .
        <urn:P> sh:path <urn:amount>; sh:minCount 1; sh:maxCount 1;
          sh:datatype <http://www.w3.org/2001/XMLSchema#integer>; sh:minInclusive 0; sh:maxExclusive 100 .
        <urn:L> sh:path <urn:link>; sh:minCount 1; sh:nodeKind sh:IRI .""")
    items = " ".join(map(str, range(width)))
    (root / "sort.rq").write_text(
        f"SELECT ?x ?y WHERE {{ VALUES ?x {{ {items} }} VALUES ?y {{ {items} }} }} "
        "ORDER BY ?y DESC(?x) LIMIT 1")
    pack = root / "data.pack"
    _, payload, _ = run(binary, ["build", "--profile", "no-rules-v1", "--sources", sources, "--pack", pack])
    receipt = json.loads(payload)
    if receipt["explicit_facts"] != 2 * nodes or receipt["inferred_facts"]:
        raise AssertionError(receipt)
    return pack


def check(binary, pack, name, opts):
    root = pack.parent
    if name.startswith("shacl"):
        args = ["validate", "--pack", pack, "--shapes", root / "roots.ttl",
                "--shapes", root / "checks.ttl", "--shape", "<urn:S>"]
        if name == "shacl_focus":
            args.extend(["--focus", "<urn:n0>"])
        observation, payload, _ = run(binary, args)
        report = json.loads(payload)["report"]
        violation, = report["violations"]
        if (report["conforms"] or report["target_count"] != (1 if name == "shacl_focus" else opts.nodes)
                or violation["focus_term"] != "<urn:n0>" or violation["source_shape"] != "urn:P"
                or violation["source_constraint_component"] != "http://www.w3.org/ns/shacl#MaxExclusiveConstraintComponent"):
            raise AssertionError((report["target_count"], violation))
        del report["kernel"]
        canonical = json.dumps(report, sort_keys=True).encode()
        return observation, hashlib.sha256(canonical).hexdigest()
    args = ["query", "--pack", pack, "--query", root / "sort.rq", "--max-scan-rows", "0"]
    limited = name == "sort_limited"
    if limited:
        args.extend(["--max-buffered-rows", str(opts.limit)])
    observation, payload, diagnostic = run(binary, args, code=2 if limited else 0)
    report = json.loads(diagnostic)
    if limited:
        if (payload or report["status"] != "buffer_budget_exceeded"
                or report["peak_buffered_rows"] != opts.limit or report["sort_comparisons"] != 0):
            raise AssertionError(report)
    else:
        def integer(n):
            return {"type": "literal", "datatype": "http://www.w3.org/2001/XMLSchema#integer", "value": str(n)}
        wanted = {"head": {"vars": ["x", "y"]},
                  "results": {"bindings": [{"x": integer(opts.width - 1), "y": integer(0)}]}}
        if report["status"] != "complete" or json.loads(payload) != wanted:
            raise AssertionError((report, payload))
    observation["query"] = report
    return observation, hashlib.sha256(payload).hexdigest()


def compare(root, opts):
    pack = setup(root, opts.before, opts.nodes, opts.width)
    binaries = {"before": opts.before, "after": opts.after}
    result = {"pack_sha256": digest(pack), "binary_sha256": {k: digest(v) for k, v in binaries.items()},
              "nodes": opts.nodes, "width": opts.width, "limit": opts.limit, "cases": {}}
    for case in ("shacl_focus", "shacl_full", "sort", "sort_limited"):
        runs = result["cases"][case] = {}
        for i in range(opts.samples + 1):
            for key in (reversed(binaries) if i % 2 else binaries):
                if key == "before" and case == "sort_limited":
                    continue  # This flag is new. Never treat a rejection as a faster complete answer.
                obs, fingerprint = check(binaries[key], pack, case, opts)
                if fingerprint != runs.setdefault("answer_sha256", fingerprint):
                    raise AssertionError((case, key, "answer changed"))
                if i:
                    runs.setdefault(key, {"samples": []})["samples"].append(obs)
        for key in binaries.keys() & runs.keys():
            for metric in ("wall_ms", "peak_rss_kib"):
                runs[key]["median_" + metric] = statistics.median(r[metric] for r in runs[key]["samples"])
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", required=True, type=Path)
    parser.add_argument("--after", required=True, type=Path)
    parser.add_argument("--nodes", type=int, default=50000)
    parser.add_argument("--width", type=int, default=1000)
    parser.add_argument("--limit", type=int, default=4096)
    parser.add_argument("--samples", type=int, default=3)
    args = parser.parse_args()
    if not sys.platform.startswith("linux"):
        parser.error("wait4 peak RSS units require Linux")
    if args.samples < 3 or args.nodes < 1 or not args.width <= args.limit < args.width ** 2 or args.width < 2:
        parser.error("need >= 3 samples, positive node count and 2 <= width <= limit < width squared")
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(compare(Path(directory), args), indent=2))
