"""Summarize checked v4_resident_baseline JSON. Never pool different suites."""
import argparse
import json
import math
import statistics
from pathlib import Path


def check(ok, message):
    if not ok:
        raise ValueError(message)


def summary(path):
    d = json.loads(path.read_text())
    b = d["benchmark"]
    ident = b["build_identity"]
    check(not any(q.get("runtime") for q in b["queries"].values()), "diagnostic run")
    check(d["status"] == "PASS" and d["build_mode"] == "release", "unverified run")
    check(d["functional"]["verified_queries"] == len(b["queries"]) == 7, "missing query")
    check(d["measurement"] == {"samples": 20, "warmups": 1}
          and d["rayon_threads"] == "4", "wrong protocol")
    suite = {k: d[k] for k in ("generator", "facts", "source_digest", "machine", "functional",
                                "measurement", "rayon_threads", "profile", "rule_count")}
    suite.update({k: ident[k] for k in ("rustc", "target", "opt_level")})
    suite["counts"] = b["facts"]
    exe = {"binary_sha256": d["binary_sha256"], **{k: ident["kernel"][k] for k in
           ("version", "source_revision", "kernel_sha256")}}
    costs = dict(b["build_ms"])
    costs["compile_materialize"] = costs["compile"] + costs["materialize"]
    costs["rss_kib"] = b["memory"]["after_validation"]["peak_rss_kib"]
    for name, case in [*b["queries"].items(), ("shacl", b["shacl"]),
                       ("focused", b["shacl_focused"])]:
        samples = sorted(case["samples_ms"])
        check(len(samples) == 20 and all(math.isfinite(x) and x > 0 for x in samples),
              "missing or invalid sample")
        costs[name + ".cold"] = case["cold_after_load_ms"]
        costs[name + ".median"] = statistics.median(samples)
        costs[name + ".p95"] = samples[math.ceil(len(samples)*.95)-1]
    check(all(x and math.isfinite(x) and x > 0 for x in costs.values()), "invalid metric")
    return {"suite": suite, "binary": exe, "ms_except_rss_kib": costs}


def compare(paths):
    runs = [summary(path) for path in paths]
    check(len(runs) == 6, "expected A B B A A B")
    a, b = runs[:2]
    check(a["binary"] != b["binary"], "identical binaries")
    for run, ref in zip(runs, [a, b, b, a, a, b]):
        check(run["suite"] == a["suite"] and run["binary"] == ref["binary"]
              and run["ms_except_rss_kib"].keys() == a["ms_except_rss_kib"].keys(),
              "different suite, host or build")
    def median(run, key):
        return statistics.median(r["ms_except_rss_kib"][key] for r in runs
                                 if r["binary"] == run["binary"])
    ratios = {k: round(median(b, k)/median(a, k), 5) for k in a["ms_except_rss_kib"]}
    return {"suite": a["suite"], "base": a["binary"], "candidate": b["binary"],
            "order": "ABBAAB", "ms_except_rss_kib": [r["ms_except_rss_kib"] for r in runs],
            "candidate_over_base": ratios}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paths", type=Path, nargs="+")
    paths = parser.parse_args().paths
    print(json.dumps(summary(paths[0]) if len(paths) == 1 else compare(paths),
                     indent=2, sort_keys=True))
