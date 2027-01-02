"""Recompute measured v0.5.0 gates. Exit 1 on unmet or missing evidence.

Only these measurements are covered. Proof review, distribution adequacy,
external allocations and host isolation require independent review.
"""
import argparse
import json
import math
from pathlib import Path
from statistics import median


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def verify(root):
    failures = []
    missing = []

    def load(name):
        path = root / (name + ".json")
        if not path.is_file():
            missing.append(name)
            return None
        return json.loads(path.read_text())

    def check(ok, label):
        if not ok:
            failures.append(label)

    for size in (100000, 1000000):
        run = load(f"compare{size}")
        if not run:
            continue
        suite = run["suite"]
        require(suite["facts"] == size and suite["functional"]["verified_queries"] == 7
                and suite["measurement"] == {"samples": 20, "warmups": 1}
                and suite["rayon_threads"] == "4", "mismatched resident protocol")
        require(run["order"] == "ABBAAB" and len(run["ms_except_rss_kib"]) == 6,
                "need three pairs")
        baseline = load("baseline-100k" if size == 100000 else "baseline-1m")
        if baseline:
            require(suite == baseline["suite"] and run["base"] == baseline["binary"],
                    "reference changed")
        observed = run["ms_except_rss_kib"]
        # Diagnostic cold samples and sub-millisecond initialization are
        # reported separately. Keep every query P95, including point reads.
        limits = {"compile_materialize": .70, "rss_kib": .70, "shacl.median": .50,
                  "focused.median": 1.10, "save": 1.10, "load": 1.10,
                  "point.p95": 1.10, "asserted_fact_count.p95": 1.10}
        for query in ("region_aggregate", "inferred_predicate_counts", "customer_region_join",
                      "closure_business_join", "bounded_property_path"):
            limits[query + ".p95"] = .50
        for name, limit in limits.items():
            numbers = [row[name] for row in observed]
            require(all(math.isfinite(x) and x > 0 for x in numbers), "invalid timing")
            value = median(numbers[i] for i in (1, 2, 5)) / median(numbers[i] for i in (0, 3, 4))
            require(round(value, 5) == run["candidate_over_base"][name], "ratio mismatch")
            check(value <= limit, f"{size} {name} {value:.4f} > {limit}")

    inc = load("incremental")
    if inc:
        require(inc["order"] == "ABBAAB", "incremental order")
        cases = {(x["changed"], x["operation"]): x for x in inc["cases"]}
        require(len(cases) == len(inc["cases"]) == 12, "expected 12 unique operations")
        for k, limit in [(10, .10), (100, .20), (1000, .40), (10000, .80)]:
            for op in ("insert", "update", "delete"):
                rows = cases[k, op]["measurements"]
                require(len(rows) == 6 and all(x["n"] == 100000 and x["operation"] == op and
                        x["changed"] == k and x["status"] == "pass" for x in rows),
                        "incremental witness missing")
                b = [rows[i] for i in (1, 2, 5)]
                if any(x["reuse"]["mode"].startswith("full") for x in b):
                    missing.append(f"local {op} {k} (full fallback)")
                    continue
                value = median(x["incremental_ms"] for x in b) / median(x["full_ms"] for x in b)
                check(value <= limit, f"local {op} {k} {value:.4f} > {limit}")

    chain, mixed = load("chain-capacity"), load("mixed-capacity")
    for n in (1000000, 10000000, 30000000, 100000000):
        for key, source in (("base", "frozen"), ("cand", "candidate")):
            c = (chain or {}).get(key + str(n), {})
            check(c.get("status") == "pass" and c.get("explicit") == n
                  and c.get("readers") == 8 and c.get("physical_quads") == n // 1000 * 1045
                  and c.get("scope") == ("serial_reload" if n == 100000000 else "overlapping_reload"),
                  f"chain {key} {n}")
            m = (mixed or {}).get(f"mix{source}-{n}", {})
            check(m.get("returncode") == 0 and m["facts"] == n and len(m["events"]) == 3
                  and m["events"][1]["quads"] == n // 1000 * 1190
                  and m["events"][2]["status"] == "pass", f"mixed {source} {n}")

    report = load("runtime")
    if report:
        require(sorted(r["facts"] for r in report["guarded"]) == [100000, 1000000],
                "runtime sizes")
        for r in report["guarded"]:
            require(len(r["queries"]) == 7, "runtime coverage")
            for key, x in r["queries"].items():
                check(x["exact"] == "pass" and x["short_work_used"] < x["work"]
                      and all(x[k] == "stopped" for k in
                              ("one_less_work", "one_less_output", "zero_timeout")),
                      f"runtime {r['facts']} {key}")
        for key in ["new-estimate", "new-estimate--correlation-skew"]:
            g = report["governed"][key]
            check(g["reference_feasible"] > 0 and
                  g["complete_with_reference"] >= .99 * g["reference_feasible"]
                  and g["overruns"] == 0 and g["witnessed_admission_rejections"] == 0, key)
    return {"measured_gates": "blocked" if failures or missing else "passed",
            "failed": failures, "missing": missing}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).with_name("v5"))
    verdict = verify(parser.parse_args().root)
    print(json.dumps(verdict, indent=2))
    raise SystemExit(int(verdict["measured_gates"] != "passed"))
