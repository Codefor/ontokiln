"""Alternate two Release CLIs over a fixed Pack. No machine-specific timing gates."""
import argparse
import hashlib
import json
from pathlib import Path
from statistics import median
import subprocess
import tempfile


def product(n, stride=1):
    values = " ".join(str(i * stride % n) for i in range(n))
    return f"WHERE {{ VALUES ?a {{ {values} }} VALUES ?b {{ {values} }} }}"


def integer(value):
    return {"type": "literal", "datatype": "http://www.w3.org/2001/XMLSchema#integer",
            "value": str(value)}


def run(binary, pack, query, expected, flags, statuses, *, baseline=False):
    cmd = [binary, "query", "--pack", pack, "--query", query, *flags]
    result = subprocess.run(cmd, capture_output=True, text=True, timeout=120)
    # Older ORDER BY can lose comparator consistency as its deadline expires.
    # Report this distinct failure only on the old side. Never count it as a
    # timeout, retry until green, or admit a crash on the candidate side.
    if (baseline and "--timeout-ms" in flags and result.returncode == 101 and not result.stdout
            and "comparison function does not correctly implement a total order" in result.stderr):
        return {"status": "baseline_sort_panic", "exit_code": 101, "elapsed_ms": None}
    if result.returncode not in (0, 2):
        raise AssertionError((cmd, result.returncode, result.stderr[:500]))
    report = json.loads(result.stderr)
    status = report["status"]
    if status not in statuses or report["scan_rows"] != 0:
        raise AssertionError(report)
    if status == "complete":
        if result.returncode or json.loads(result.stdout) != expected:
            raise AssertionError(result)
    elif result.returncode != 2 or result.stdout:
        raise AssertionError(result)
    if ("--analyze" in flags) != (report.pop("explanation") is not None):
        raise AssertionError("unexpected explanation state")
    return report


def summary(values):
    groups = {}
    for row in values:
        groups.setdefault(row["status"], []).append(row["elapsed_ms"])
    return {"samples": values, "counts": {k: len(v) for k, v in groups.items()},
            "median_ms": {k: median(v) for k, v in groups.items() if None not in v}}


def compare(root, args):
    pack = root / "graph.pack"
    data = root / "data"
    data.mkdir()
    (data / "graph.nt").write_text("<urn:a> <urn:p> <urn:b> .\n")
    subprocess.run([args.after, "build", "--sources", data, "--pack", pack,
                    "--profile", "no-rules-v1"], check=True, capture_output=True)
    binaries = {"before": args.before, "after": args.after}
    result = {"pack_sha256": hashlib.sha256(pack.read_bytes()).hexdigest(),
              "binary_sha256": {k: hashlib.sha256(v.read_bytes()).hexdigest()
                                for k, v in binaries.items()},
              "timeout_ms": args.timeout_ms, "cases": {}}
    for name, text, answer in [
        ("count", "SELECT (COUNT(*) AS ?n) " + product(1700), {"n": integer(1700**2)}),
        ("reverse", "SELECT ?a ?b " + product(160) + " ORDER BY DESC(?b) ?a LIMIT 1",
         {"a": integer(0), "b": integer(159)}),
        # 73 and 160 are coprime, yielding the same answers in a mixed input order.
        ("sort", "SELECT ?a ?b " + product(160, 73) + " ORDER BY DESC(?b) ?a LIMIT 1",
         {"a": integer(0), "b": integer(159)}),
    ]:
        query = root / (name + ".rq")
        query.write_text(text)
        expected = {"head": {"vars": list(answer)}, "results": {"bindings": [answer]}}
        # Warm both binaries, independently check the complete answers, then
        # force a deterministic interruption even on hosts faster than the timer.
        for binary in binaries.values():
            run(binary, pack, query, expected, ["--max-scan-rows", "0"], {"complete"})
        op, unit = ("join", "candidates") if name == "count" else ("sort", "comparisons")
        stopped = run(args.after, pack, query, expected, [f"--max-{op}-{unit}", "1000"],
                      {f"{op}_budget_exceeded"})
        if stopped[f"{op}_{unit}"] != 1000:
            raise AssertionError(stopped)
        cases = result["cases"][name] = {"budget": stopped}
        for mode, flags in [
            ("timeout", ["--timeout-ms", str(args.timeout_ms)]),
            ("metered", ["--max-scan-rows", "0"]),
            ("analyze", ["--analyze"]),
        ]:
            statuses = {"complete", "timed_out"} if mode == "timeout" else {"complete"}
            rows = {key: [] for key in binaries}
            for i in range(args.samples):
                for key in (reversed(binaries) if i % 2 else binaries):
                    rows[key].append(run(binaries[key], pack, query, expected, flags, statuses,
                                         baseline=key == "before"))
            cases[mode] = {key: summary(values) for key, values in rows.items()}
        if name == "sort" and args.stress:
            rows = {key: [] for key in binaries}
            for i in range(args.stress):
                ms = (80, 40, 50, 60, 70, 90, 100, 110, 120, 30)[i % 10]
                for key in (reversed(binaries) if i % 2 else binaries):
                    sample = run(binaries[key], pack, query, expected, ["--timeout-ms", str(ms)],
                                 {"complete", "timed_out"}, baseline=key == "before")
                    rows[key].append(dict(sample, timeout_ms=ms))
            cases["stress"] = rows
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--after", type=Path, required=True)
    parser.add_argument("--samples", type=int, default=5)
    parser.add_argument("--timeout-ms", type=int, default=80)
    parser.add_argument("--stress", type=int, default=0,
                        help="additional mixed-sort runs per binary at 30-120 ms deadlines")
    options = parser.parse_args()
    if options.samples < 3 or options.timeout_ms <= 0 or options.stress < 0:
        parser.error("need >= 3 samples, a positive timeout and nonnegative stress count")
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(compare(Path(directory), options), indent=2))
