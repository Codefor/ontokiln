"""Linux release A/B for a single hash bucket, full use and distinct keys."""
import argparse
import json
from pathlib import Path
from statistics import median
import sys
import tempfile

from v4_operator_memory import digest, run


def workload(n, op, mode):
    # Subquery slices keep two independent inputs and the hash algorithm.
    left, right = "?x <urn:probe> ?k", "?v <urn:build> ?k"
    if mode == "unique":
        left, right = "?k <urn:probe> ?x", "?k <urn:build> ?v"
    probe = f"{{ SELECT ?k ?x WHERE {{ {left} }} LIMIT {5*n} }}"
    build = f"{{ SELECT ?k ?v WHERE {{ {right} }} LIMIT {n} }}"
    # Equal cardinality estimates pick the first input for an inner join.
    # Put the build there even when the planner caps both estimates.
    body = f"{probe} {op} {build}" if op else f"{build} {probe}"
    query = f"SELECT ?x ?v WHERE {{ {body} }} LIMIT {1 if mode == 'first' else n}"
    if mode == "first":
        def uri(value):
            return {"type": "uri", "value": f"urn:r{value:08}"}
        expected = {"head": {"vars": ["x", "v"]},
                    "results": {"bindings": [{"x": uri(0), "v": uri(n - 1)}]}}
    else:
        query = f"SELECT (COUNT(*) AS ?n) WHERE {{ {{ {query} }} }}"
        expected = {"head": {"vars": ["n"]}, "results": {"bindings": [{"n": {
            "type": "literal", "datatype": "http://www.w3.org/2001/XMLSchema#integer",
            "value": str(n)}}]}}
    return query, expected


def compare(root, args):
    sources = root / "data"
    sources.mkdir()
    with (sources / "links.nt").open("w") as f:
        for i in range(args.rows):
            for p in ("build", "probe"):
                f.write(f"<urn:r{i:08}> <urn:{p}> <urn:k> .\n")
    pack, rq = root / "data.pack", root / "query.rq"
    run(args.before, ["build", "--profile", "no-rules-v1", "--sources", sources, "--pack", pack])
    binaries = {"before": args.before, "after": args.after}
    result = {"pack": digest(pack), "binaries": {k: digest(v) for k, v in binaries.items()},
              "bucket_rows": args.rows, "cases": {}}
    modes = ("first",) if args.first_only else ("first", "all", "unique")
    for op in ("", "OPTIONAL"):
        for mode in modes:
            query, expected = workload(args.rows, op, mode)
            rq.write_text(query)
            case = result["cases"][f"{op or 'inner'}-{mode}"] = {}
            for i in range(args.samples + 1):
                for key in (reversed(binaries) if i % 2 else binaries):
                    obs, answer, raw = run(binaries[key], [
                        "query", "--pack", pack, "--query", rq, "--max-scan-rows", str(2*args.rows)])
                    report = json.loads(raw)
                    if report["status"] != "complete" or json.loads(answer) != expected:
                        raise AssertionError((query, key, report, answer[:512]))
                    want = 1 if mode == "first" and key == "after" else args.rows
                    scans = 2 * args.rows if mode == "unique" else args.rows + 1
                    if report["join_candidates"] != want or report["scan_rows"] != scans:
                        raise AssertionError((query, key, report))
                    if mode == "first" and report["peak_buffered_rows"] != args.rows * (2 if key == "before" else 1):
                        raise AssertionError((query, key, report))
                    if i:
                        obs.update({k: report[k] for k in
                                    ("scan_rows", "join_candidates", "peak_buffered_rows", "elapsed_ms")})
                        case.setdefault(key, {"samples": []})["samples"].append(obs)
            for stats in case.values():
                stats["median"] = {k: median(x[k] for x in stats["samples"]) for k in stats["samples"][0]}
    return result


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--before", type=Path, required=True)
    cli.add_argument("--after", type=Path, required=True)
    cli.add_argument("--rows", type=int, default=100000)
    cli.add_argument("--samples", type=int, default=5)
    cli.add_argument("--first-only", action="store_true",
                     help="run just the two LIMIT 1 queries for large buckets")
    args = cli.parse_args()
    if not sys.platform.startswith("linux") or args.samples < 3 or not 2 <= args.rows <= 10000000:
        cli.error("requires Linux, at least three samples and 2..10000000 rows per side")
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(compare(Path(tmp), args), indent=2))
