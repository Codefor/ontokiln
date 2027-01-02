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
        value = json.loads(path.read_text())
        require(isinstance(value, dict) and value, f"empty or invalid evidence {name}")
        return value

    def check(ok, label):
        if not ok:
            failures.append(label)

    identities = {}
    for name in ("frozen", "candidate"):
        manifest = root / (name + ".sha256")
        if not manifest.is_file():
            missing.append(manifest.name)
            continue
        identities[name] = {f: digest for digest, f in
                            (line.split() for line in manifest.read_text().splitlines())}
    queries = {"point", "asserted_fact_count", "region_aggregate", "customer_region_join",
               "inferred_predicate_counts", "closure_business_join", "bounded_property_path"}
    resident = {}
    for size, suffix in ((100000, ""), (1000000, ""),
                         (100000, "-sequential"), (1000000, "-sequential")):
        run = load(f"compare{size}{suffix}")
        if not run:
            continue
        if suffix and size in resident:
            require(all(resident[size][k] == run[k] for k in ("suite", "base", "candidate")),
                    "repeat changed suite or binaries")
        resident.setdefault(size, run)
        for source, kind in (("frozen", "base"), ("candidate", "candidate")):
            if source in identities:
                require(run[kind]["binary_sha256"] == identities[source]["v4_resident_bench"],
                        "unexpected resident binary")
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
            check(value <= limit, f"{size}{suffix} {name} {value:.4f} > {limit}")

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
                require(all(math.isfinite(x[k]) and x[k] > 0 for x in rows
                            for k in ("incremental_ms", "full_ms")), "invalid incremental timing")
                value = median(x["incremental_ms"] for x in b) / median(x["full_ms"] for x in b)
                check(value <= limit, f"local {op} {k} {value:.4f} > {limit}")

    chain, mixed = load("chain-capacity"), load("mixed-capacity")
    for n in (1000000, 10000000, 30000000, 100000000):
        for key, source in (("base", "frozen"), ("cand", "candidate")):
            c = (chain or {}).get(key + str(n), {})
            if c and resident:
                kernel = "base" if key == "base" else "candidate"
                require(all(x[kernel]["kernel_sha256"] == c["kernel"] for x in resident.values()),
                        "unexpected chain kernel")
            check(c.get("status") == "pass" and c.get("explicit") == n
                  and c.get("readers") == 8 and c.get("physical_quads") == n // 1000 * 1045
                  and c.get("scope") == ("serial_reload" if n == 100000000 else "overlapping_reload"),
                  f"chain {key} {n}")
            if key == "cand" and c.get("status") == "pass":
                check(c["inventory"] == chain.get("base" + str(n), {}).get("inventory")
                      and c["inventory"]["bytes"] > 0 and len(c["inventory"]["sha256"]) == 64,
                      f"chain Pack mismatch {n}")
            m = (mixed or {}).get(f"mix{source}-{n}", {})
            if m and source in identities:
                require(m["binary_sha256"] == identities[source]["v5_mixed"]
                        and m["address_limit_mib"] == 6000, "mixed protocol changed")
            check(m.get("returncode") == 0 and m["facts"] == n and len(m["events"]) == 3
                  and m["events"][0]["physical_asserted"] == n
                  and m["events"][1]["inferred"] == n // 1000 * 190
                  and m["events"][2]["scope"] == "serial_reload"
                  and m["events"][1]["quads"] == n // 1000 * 1190
                  and m["events"][2]["status"] == "pass", f"mixed {source} {n}")

    report = load("runtime")
    if report:
        require(sorted(r["facts"] for r in report["guarded"]) == [100000, 1000000],
                "runtime sizes")
        for r in report["guarded"]:
            require(set(r["queries"]) == queries, "runtime coverage")
            run = resident.get(r["facts"])
            if run:
                require(r["input"] == run["suite"]["source_digest"]
                        and r["binary"] == run["candidate"]["binary_sha256"],
                        "runtime suite changed")
            for key, x in r["queries"].items():
                check(x["exact"] == "pass" and 0 <= x["short_work_used"] < x["work"] and x["output_bytes"] > 0
                      and all(x[k] == "stopped" for k in
                              ("one_less_work", "one_less_output", "zero_timeout")),
                      f"runtime {r['facts']} {key}")
        for key, original, trials in [("new-estimate", "estimate", 45),
                                      ("new-estimate--correlation-skew", "estimate--correlation-skew", 20),
                                      ("candidate-orders", "frozen-orders", 400)]:
            g = report["governed"][key]
            ref = report["governed"][original]
            require(g["input"] == ref["input"] and g["trials"] == ref["trials"] == trials
                    and sum(g["status"].values()) == trials, "governed matrix changed")
            check(0 < ref["reference_feasible"] <= g["reference_feasible"] <= trials and
                  0 <= g["complete_with_reference"] <= min(g["complete"], g["reference_feasible"]) and
                  g["complete_with_reference"] >= .99 * g["reference_feasible"]
                  and g["overruns"] == 0 and g["witnessed_admission_rejections"] == 0, key)
        for kind in ("padded", "mixed-width", "wide-head"):
            key = "candidate-" + kind
            probe = report["recursive"][key]
            if kind != "wide-head":
                check(probe["usage"]["rounds"] == 4097, key + " depth")
            for prefix in (("", "tight_") if kind == "wide-head" else ("",)):
                bound, actual = probe[prefix + "envelope"], probe[prefix + "usage"]
                check(0 <= actual["work"] <= bound["work_upper"]
                      and 0 <= actual["peak_bytes"] <= bound["reservation"]
                      and 0 <= actual["rounds"] <= bound["max_rounds"], key + " " + prefix + "usage")
    return {"measured_gates": "blocked" if failures or missing else "passed",
            "failed": failures, "missing": missing}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=Path(__file__).with_name("v5"))
    verdict = verify(parser.parse_args().root)
    print(json.dumps(verdict, indent=2))
    raise SystemExit(int(verdict["measured_gates"] != "passed"))
