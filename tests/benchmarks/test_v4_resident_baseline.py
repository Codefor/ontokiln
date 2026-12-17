#!/usr/bin/env python3
"""Same-machine regression gates, using synthetic timings independent of Rust."""
import copy
from pathlib import Path
import sys
import unittest
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "benchmarks"))
from v4_resident_baseline import (annotate_comparison, check_focused, compare_reports,
                                  suite_digest)


def report():
    return {
        "schema_version": "ontokiln-v4-resident-regression/v2",
        "status": "PASS", "generator": "fixture/v1",
        "facts": 100, "profile": "datalog-v1",
        "rule_count": 1, "source_digest": "source", "machine": {"id": "machine"},
        "build_mode": "release", "rayon_threads": "1",
        "measurement": {"samples": 3, "warmups": 1},
        "benchmark": {
            "build_identity": {"rustc": "rustc fixture", "target": "fixture",
                               "profile": "release", "opt_level": "3",
                               "kernel": "before"},
            "build_ms": {"compile": 10, "materialize": 20, "save": 30, "load": 40},
            "queries": {"lookup": {"cold_after_load_ms": 5, "median_ms": 1}},
            "shacl": {"cold_after_load_ms": 100, "median_ms": 10},
            "shacl_focused": {"cold_after_load_ms": 80, "after_full_ms": 2,
                              "median_ms": 1, "load_ms": 40},
        },
    }


class Compare(unittest.TestCase):
    def test_cold_and_hot_measurements_are_compared_and_code_can_change(self):
        before = report(); after = copy.deepcopy(before)
        after["benchmark"]["build_identity"]["kernel"] = "after"
        after["benchmark"]["queries"]["lookup"]["cold_after_load_ms"] = 10
        actual = compare_reports(before, after)
        self.assertEqual(actual["first.query.lookup"]["ratio"], 2)
        self.assertIn("first.shacl", actual)
        self.assertIn("first.shacl_focused", actual)
        self.assertIn("hot.query.lookup", actual)

    def test_focused_first_request_is_independent_of_warm_graph_and_load(self):
        for key, metric in [("cold_after_load_ms", "first.shacl_focused"),
                            ("after_full_ms", "after_full.shacl_focused"),
                            ("median_ms", "hot.shacl_focused"),
                            ("load_ms", "load.shacl_focused")]:
            with self.subTest(key=key):
                before, after = report(), report()
                after["benchmark"]["shacl_focused"][key] *= 2
                self.assertEqual(annotate_comparison(after, before, 1.25), [metric])

    def test_preheated_or_incomplete_focused_measurements_are_rejected(self):
        old = report()
        old["schema_version"] = "ontokiln-v4-resident-regression/v1"
        old["benchmark"]["shacl_focused"] = {"first_ms": 2, "median_ms": 1}
        with self.assertRaisesRegex(AssertionError, "not comparable"):
            compare_reports(old, report())
        for key in ("cold_after_load_ms", "after_full_ms", "load_ms", "median_ms"):
            for value in (None, -1, True, float("nan"), float("inf")):
                after = report()
                focus = after["benchmark"]["shacl_focused"]
                if value is None:
                    del focus[key]
                else:
                    focus[key] = value
                with self.subTest(key=key, value=value), self.assertRaisesRegex(
                        AssertionError, "shacl_focused"):
                    compare_reports(report(), after)

    def test_single_target_count_does_not_establish_focus_identity(self):
        data = report()["benchmark"]
        focus = data["shacl_focused"]
        focus["samples_ms"] = [1]
        coverage = {"shape": "urn:ontokiln:kernel-bench:ProbeShape", "target_count": 1,
                    "focus_nodes": ["<urn:ontokiln:kernel-bench:order/000000000>"]}
        focus["result"] = {"checked_shapes": 1, "conforms": True, "violations": 0,
                           "target_count": 1, "coverage": [coverage]}
        check_focused(data, 1)
        for change in ({"shape": "urn:other"}, {"focus_nodes": ["<urn:other>"]}):
            focus["result"]["coverage"] = [{**coverage, **change}]
            with self.assertRaisesRegex(AssertionError, "ProbeShape"):
                check_focused(data, 1)

    def test_changed_or_missing_environment_is_rejected(self):
        for key in ("machine", "build_mode", "rayon_threads", "measurement", "source_digest"):
            for missing in (True, False):
                with self.subTest(key=key, missing=missing):
                    after = report()
                    if missing: del after[key]
                    else: after[key] = "different"
                    with self.assertRaisesRegex(AssertionError, "not comparable"):
                        compare_reports(report(), after)

    def test_toolchain_target_and_query_suite_are_frozen(self):
        for key in ("rustc", "target", "profile", "opt_level"):
            for missing in (True, False):
                with self.subTest(key=key, missing=missing):
                    after = report()
                    identity = after["benchmark"]["build_identity"]
                    if missing: del identity[key]
                    else: identity[key] = "different"
                    with self.assertRaisesRegex(AssertionError, "not comparable"):
                        compare_reports(report(), after)
        after = report(); after["benchmark"]["queries"] = {}
        with self.assertRaisesRegex(AssertionError, "measurement suites"):
            compare_reports(report(), after)


    def test_query_and_shapes_content_are_in_source_digest(self):
        corpus = {"generator": "fixture/v1", "files": [
            {"file": "input/data.nt", "sha256": "abc"}]}
        rules = {"rules": []}
        queries = [{"name": "probe", "query": "SELECT * WHERE {?s ?p ?o}",
                    "view": "closure"}]
        original = suite_digest(corpus, rules, queries, b"shapes")
        altered = copy.deepcopy(queries)
        altered[0]["query"] += " LIMIT 1"
        self.assertNotEqual(original, suite_digest(corpus, rules, altered, b"shapes"))
        altered = copy.deepcopy(queries)
        altered[0]["view"] = "asserted"
        self.assertNotEqual(original, suite_digest(corpus, rules, altered, b"shapes"))
        self.assertNotEqual(original, suite_digest(corpus, rules, queries, b"new-shapes"))

    def test_threshold_failure_marks_output_fail_and_success_stays_pass(self):
        before = report(); after = copy.deepcopy(before)
        after["benchmark"]["queries"]["lookup"]["median_ms"] = 2
        failed = annotate_comparison(after, before, 1.25)
        self.assertEqual(failed, ["hot.query.lookup"])
        self.assertEqual(after["status"], "FAIL")
        self.assertEqual(after["regression_failures"], failed)
        passing = report()
        self.assertEqual(annotate_comparison(passing, before, 1.25), [])
        self.assertEqual(passing["status"], "PASS")
        with self.assertRaisesRegex(AssertionError, "ratio"):
            annotate_comparison(report(), before, 0.5)


if __name__ == "__main__": unittest.main()
