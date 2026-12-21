"""Check that a good coverage total cannot hide a missing API or a wrong edge."""
from pathlib import Path
import re
import runpy
import unittest
from unittest.mock import patch

gate = runpy.run_path(str(Path(__file__).with_name("check-api-audit.py")))
product, source, methods = gate["registries"]()
doc = (gate["ROOT"] / gate["DOC"]).read_text()
audit = gate["audit"]
# Exercise closure checks independently of which obligations have already closed.
open_doc = re.sub(r"\[已证\]\([^)]+\)", "待证", doc)


class AuditTests(unittest.TestCase):
    def change(self, before, after, text=open_doc):
        self.assertIn(before, text)
        return text.replace(before, after, 1)

    def test_frozen_and_initial(self):
        for base in ("", doc):
            audit(doc, product, source, methods, base)

    def test_controlled_reads_block_both_commitments(self):
        groups, api = audit(open_doc, product, source, methods)
        for key, row in api.items():
            if key != "AP11":
                row[-1] = "reviewed"
        pending, features = gate["remaining"](groups, api)
        self.assertEqual(pending, {"AP11"})
        self.assertEqual({k.split()[0] for k, v in features.items() if v}, {"1", "2"})

    def test_one_gap_per_feature_cannot_be_hidden_by_other_proofs(self):
        groups, api = audit(open_doc, product, source, methods)
        one_each = {row[0].split()[0] for row in groups.values()}
        for key in api.keys() - one_each:
            api[key][-1] = "reviewed"
        pending, features = gate["remaining"](groups, api)
        self.assertEqual(pending, one_each)
        self.assertTrue(all(features.values()))

    def test_every_decision_has_its_own_controls(self):
        _, api = audit(doc, product, source, methods)
        gate["reviewed_evidence"](api, source)

    def test_wrong_proof_or_unpaired_control_is_rejected(self):
        _, api = audit(doc, product, source, methods)
        for token in ("crates/compiler/src/v4_materialize/ReuseProof#partition_result",
                      "changed_base", "decision-14",
                      "error_paths_and_relative_iris_do_not_trust_an_apparent_hit"):
            def omit(path):
                return path.read_text().replace(f"`{token}`", "`unrelated`")
            with self.subTest(token=token), self.assertRaisesRegex(ValueError, "Missing AP14"):
                gate["reviewed_evidence"](api, source, read=omit)

    def test_initial_inventory_requires_all_registered_decisions(self):
        _, api = audit(doc, product, source, methods)
        def omit(path):
            return path.read_text().replace(",per_key,", ",")

        with self.assertRaisesRegex(ValueError, "registry for AP16"):
            gate["reviewed_evidence"](api, source, read=omit)

    def test_shared_source_owner_cannot_hide_a_missing_witness(self):
        # AP11 and AP16 both use Q4. A module's owner alone is insufficient.
        _, api = audit(open_doc, product, source, methods)
        for replacement, error in [("", "Unassigned independent"), (",sticky_stop", "reused independent")]:
            def weaken(path):
                return path.read_text().replace(",promotion\t", replacement + "\t")

            with self.subTest(replacement=replacement), self.assertRaisesRegex(ValueError, error):
                gate["reviewed_evidence"](api, source, read=weaken)

    def test_no_recycling_acceptance_records(self):
        _, api = audit(doc, product, source, methods)
        api["AP16"][-1] = api["AP14"][-1]
        with self.assertRaisesRegex(ValueError, "Duplicate acceptance record"):
            gate["reviewed_evidence"](api, source)

    def test_requirements_cannot_silently_disappear(self):
        _, api = audit(doc, product, source, methods)
        prior = (gate["ROOT"] / gate["EVIDENCE"]).read_text()
        with self.assertRaisesRegex(ValueError, "Removed evidence requirement"):
            gate["reviewed_evidence"](api, source, prior.replace("insertion,", "insertion,prior,"))

    def test_missing_product(self):
        extra = {**product, "AP99": ("-", "new", "-", "new_proof")}
        with self.assertRaisesRegex(ValueError, "Unmapped API"):
            audit(doc, extra, source, methods)

    def test_moved_while_totals_match(self):
        moved = self.change("AP14 AP15 AP16", "AP14 AP16").replace(
            "| 5 单条事实解释 | AP12 |", "| 5 单条事实解释 | AP12 AP15 |")
        with self.assertRaisesRegex(ValueError, "removed audit bindings"):
            audit(moved, product, source, methods, doc)
        with self.assertRaisesRegex(ValueError, "Wrong business commitment for AP15"):
            audit(moved, product, source, methods)

    def test_source_evidence_still_exists_elsewhere(self):
        changed = self.change("AP14 | C1 C2", "AP14 | C2")
        with self.assertRaisesRegex(ValueError, "removed audit bindings"):
            audit(changed, product, source, methods, doc)

    def test_engine_owner(self):
        changed = self.change("AP05 | P8 P9 E1", "AP05 | P8 E1")
        with self.assertRaisesRegex(ValueError, "load_pack_with_manifest"):
            audit(changed, product, source, methods)

    def with_assumptions(self, assumptions):
        return re.sub(r"(?m)^(\| AP03 \| [^|]+ \| )[^|]+ \|",
                      lambda m: m[1] + assumptions + " |", open_doc, count=1)

    def test_scope_requires_review(self):
        narrower = self.with_assumptions("B2")
        broader = self.with_assumptions("B2 B3")
        with self.assertRaisesRegex(ValueError, "wider trust"):
            audit(broader, product, source, methods, narrower)
        audit(narrower, product, source, methods, broader)

    def test_discharge_last_assumption(self):
        before = self.with_assumptions("B2")
        after = self.with_assumptions("-")
        audit(after, product, source, methods, before)
        with self.assertRaisesRegex(ValueError, "wider trust"):
            audit(before, product, source, methods, after)

    def test_unknown_source_and_boundary(self):
        for text in [self.change("AP14 | C1", "AP14 | C999"),
                     self.with_assumptions("B99")]:
            with self.assertRaises(ValueError):
                audit(text, product, source, methods)

    def test_broken_link(self):
        with self.assertRaisesRegex(ValueError, "Invalid local audit link"):
            audit(self.change("(../src/identity.rs)", "(../src/missing.rs)"),
                  product, source, methods)

    def test_cannot_close_with_label_only(self):
        with self.assertRaisesRegex(ValueError, "evidence link"):
            audit(self.change("| 待证 |", "| 已证 |"), product, source, methods)

    def test_audit_is_not_its_own_evidence(self):
        text = self.change("| 待证 |", "| [已证](core-v4-audit.md) |")
        with self.assertRaisesRegex(ValueError, "Invalid evidence path"):
            audit(text, product, source, methods)

    def test_evidence_needs_exact_module_and_theorem(self):
        # Check the citation syntax only. No theorem sufficiency is implied.
        text = self.change("| 待证 |", "| [已证](core-coverage.md) |")
        for bad in ["AP01 `src/engine/RoutesProof#build_path`",
                    "AP01 `src/engine/ApiProof#build_wrong`",
                    "AP02 `src/engine/ApiProof#build`"]:
            with patch.object(Path, "read_text", return_value=bad):
                with self.assertRaisesRegex(ValueError, "registered source theorem"):
                    audit(text, product, source, methods)
        with patch.object(Path, "read_text", return_value="AP01 `src/engine/ApiProof#build`"):
            audit(text, product, source, methods)


if __name__ == "__main__":
    unittest.main()
