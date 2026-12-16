"""Exercise the real .olean reader on same-name replacements in isolation."""
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from core_obligations import PROJECT, SCAN, check_specs, compare, compare_dataset, compare_pulls, inspect_group


class InterfaceTests(unittest.TestCase):
    def read(self, source, model=None, specs=None, module="src/Model", boundaries=None, required=(),
             dataset=None, projected=None, names=("checked",)):
        lean = Path(os.environ["PACK_LEAN_BIN"]).resolve() / "lean"
        with TemporaryDirectory() as tmp:
            def compile_module(module, body):
                path = Path(tmp, module + ".lean")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(body)
                subprocess.run([lean, "-o", module + ".olean", module + ".lean"], cwd=tmp,
                               env=dict(os.environ, LEAN_PATH=tmp), check=True)

            if model is not None:
                compile_module(module, model)
                source = "import " + module.replace("/", ".") + "\n" + source
            # Both the specification and its proof must compile before rejection.
            compile_module("Fixture", source)
            return inspect_group(lean, [tmp], {("Fixture", name) for name in names},
                                 {} if specs is None else specs, boundaries, required, dataset, projected)[0]

    def test_pull_proof_reuse(self):
        def capture(name, value=3, bound=4, alternate=False):
            dataset, specs, projected = {}, {}, {}
            model = f"theorem {name} : {value} < {bound} := by decide"
            proof = (f"def index : Fin {bound} := ⟨{value}, {name}⟩\n"
                     f"theorem checked : index.val = {value} := rfl")
            types = self.read(proof, model, specs, "DatasetRust", dataset=dataset,
                              projected=projected if alternate else None)
            return types, specs, dataset, projected

        independent = capture(PROJECT, alternate=True)
        joint = capture(SCAN)[:3]
        self.assertNotEqual(independent[1], joint[1])
        compare_pulls(*independent, *joint)
        with self.assertRaisesRegex(ValueError, "bound proofs"):
            compare_pulls(*independent, *capture(SCAN, bound=5)[:3])
        with self.assertRaisesRegex(ValueError, "pull dependency"):
            compare_pulls(*independent, joint[0], {}, joint[2])
        with self.assertRaisesRegex(ValueError, "pull proposition"):
            compare_pulls(*independent, {}, *joint[1:])

    def test_dataset_body_drift(self):
        proof = "theorem checked : ontokiln_reasoner.next 0 = 0 := rfl"
        original, changed = {}, {}
        for expr, rows in [("_x", original), ("0", changed)]:
            self.read(proof, f"def ontokiln_reasoner.next (_x : Nat) := {expr}",
                      module="DatasetRust", dataset=rows)
        compare_dataset(original, original.copy())
        with self.assertRaisesRegex(ValueError, "ontokiln_reasoner.next"):
            compare_dataset(original, changed)
        with self.assertRaisesRegex(ValueError, "Missing Dataset"):
            compare_dataset({}, {})

    def test_type_contract(self):
        original = self.read("theorem checked (p q : Prop) : p ∧ q → p := And.left")
        compare(original, self.read("theorem checked (a b : Prop) : a ∧ b → a := by intro h; exact h.1"))
        weakened = self.read("theorem checked (p q : Prop) : p ∧ q → q := And.right")
        with self.assertRaisesRegex(ValueError, "proposition changed"):
            compare(original, weakened)

    def test_same_name_replacements(self):
        for bad, reason in [
            ("theorem checked : True := by trivial", "trivial proposition"),
            ("theorem checked (x : Nat) : x = x := rfl", "trivial proposition"),
            ("theorem checked (p : Prop) : p ↔ p := Iff.rfl", "trivial proposition"),
            ("theorem checked (p : Prop) : p → p := fun h => h", "restated premise"),
            ("def checked : Nat := 0", "public theorem"),
            ("axiom extra : False\ntheorem checked : False := extra", "unexpected axiom"),
            ("/-\ntheorem checked : True := by trivial\n-/", "unique theorem"),
        ]:
            with self.subTest(reason=reason), self.assertRaisesRegex(RuntimeError, reason):
                self.read(bad)

    def test_inconsistent_premises(self):
        # All inputs below are accepted by the Lean kernel as theorems.
        for source in [
            "theorem checked (p : Prop) : False → p := False.elim",
            "theorem checked (p : Prop) (h : p) (bad : ¬p) : False := bad h",
            "theorem checked (h : (0 : Nat) = 1) : False := by contradiction",
            "structure Input : Prop where\n  ok : False\n"
            "theorem checked (h : Input) : False := h.ok",
            "structure Input (p : Prop) : Prop where\n  ok : p ∧ ¬p\n"
            "theorem checked (p : Prop) (h : Input p) : False := h.ok.2 h.ok.1",
        ]:
            with self.subTest(source=source), self.assertRaisesRegex(RuntimeError, "contradictory premises"):
                self.read(source)
        self.read("theorem checked (p : Prop) (h : p ∨ ¬p) : ¬p ∨ p := h.symm")
        with self.assertRaisesRegex(RuntimeError, "trivial proposition"):
            self.read("theorem checked (_ : Nat) : True := trivial")

    def test_indirect_definition_changes(self):
        model = ("private def accepts (x : Nat) := x = 8\n"
                 "def target (x : Nat) : Prop := accepts x\n"
                 "def unrelated := 4")
        proof = "theorem checked : target 8 := by rfl"
        original, changed, rewritten = {}, {}, {}
        ty = self.read(proof, model, original)
        other = self.read("theorem checked : target 8 := by exact Or.inl rfl",
                          model.replace("x = 8", "x = 8 ∨ x = 0"), changed)
        compare(ty, other)  # Type-only audit cannot distinguish these.
        self.assertIn(("src/Model", "target"), original)
        with self.assertRaisesRegex(ValueError, "accepts"):
            check_specs(original, changed)
        # Unrelated code, comments, binder names and proof tactics are free to change.
        same = self.read("theorem checked : target 8 := by exact Eq.refl 8",
                         model.replace(" := 4", " := 5").replace("x", "y") + "\n-- note", rewritten)
        compare(ty, same)
        check_specs(original, rewritten)

    def test_shared_specification_in_each_capture(self):
        model = "def request (x : Nat) := x = 8"
        proof = "theorem checked : request 8 := by rfl"
        shared = {}
        required = {("src/Model", "request")}
        self.read(proof, model, shared, required=required)
        # Merely importing the shared definition in the second capture
        # leaves its obligation disconnected even though the union is intact.
        with self.assertRaisesRegex(ValueError, "Missing shared specification"):
            self.read("theorem checked : 0 ≤ 8 := by decide", model, shared, required=required)
        with self.assertRaisesRegex(ValueError, "inconsistent Lean dependency"):
            self.read("theorem checked : request 8 := by exact Or.inl rfl",
                      model + " ∨ x = 0", shared, required=required)

    def test_capture_can_mask_a_disconnected_callback(self):
        model = "def charge (n : Nat) := n + 1"
        source = ("theorem decision : charge 2 = 3 := rfl\n"
                  "def callback (n : Nat) := n + 1\n"
                  "theorem checked : callback 2 = 3 := rfl")
        edge = ("rust", "ManifestRust", "charge")
        shared = {}
        group, single, connected = set(), set(), set()
        self.read(source, model, shared, "ManifestRust", group, names=("decision", "checked"))
        self.read(source, model, shared, "ManifestRust", single)
        self.read(source.replace("n + 1", "charge n"), model, {}, "ManifestRust", connected)
        self.assertIn(edge, group)
        self.assertNotIn(edge, single)
        self.assertIn(edge, connected)

    def test_module_boundaries(self):
        original, changed, edges = {}, {}, set()
        model = "def accepts (x : Nat) := x = 8"
        proof = "theorem checked : accepts 8 := by rfl"
        # A suffix and a familiar namespace do not designate a generated module.
        ty = self.read(proof, model, original, "OutsideRust")
        compare(ty, self.read("theorem checked : accepts 8 := by exact Or.inl rfl",
                             model + " ∨ x = 0", changed, "OutsideRust"))
        with self.assertRaisesRegex(ValueError, "accepts"):
            check_specs(original, changed)
        self.read(proof, model, module="FullPack", boundaries=edges)
        self.assertIn(("rust", "FullPack", "accepts"), edges)
        with self.assertRaisesRegex(ValueError, "shadows library"):
            self.read(proof, model, module="Mathlib/Local")

    def test_assumption_fields_and_opaque_definitions(self):
        for model, weak, proof, name in [
            ("structure Input : Prop where\n  ok : True",
             "structure Input : Prop where\n  ok : 1 = 1",
             "theorem checked (_ : Input) (x : Nat) : 0 ≤ x := Nat.zero_le _", "Input.mk"),
            ("opaque limit : Nat := 7", "opaque limit : Nat := 0",
             "theorem checked : 0 ≤ limit := Nat.zero_le _", "limit"),
        ]:
            with self.subTest(name=name):
                original, different = {}, {}
                compare(self.read(proof, model, original), self.read(proof, weak, different))
                with self.assertRaisesRegex(ValueError, name):
                    check_specs(original, different)


if __name__ == "__main__":
    unittest.main()
