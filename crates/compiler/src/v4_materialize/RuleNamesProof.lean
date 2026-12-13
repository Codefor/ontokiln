import Lean.Util.CollectAxioms
import Lean.Elab.Command
import crates.compiler.src.v4_materialize.SlotPlanProof

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas

namespace RuleNames

variable {K E : Type} {eq : slot_plan.Equality E K}

def FilterOf (value iri resource literal : K) : Option filters.Check → Prop
  | some .Iri => value = iri
  | some .Resource => value ≠ iri ∧ value = resource
  | some .Literal => value ≠ iri ∧ value ≠ resource ∧ value = literal
  | none => value ≠ iri ∧ value ≠ resource ∧ value ≠ literal

theorem filter_kind_correct (law : SlotPlan.EqualityLaw eq) (copy : core.marker.Copy K)
    (value iri resource literal : K) :
    rule_ir.filter_kind copy eq value iri resource literal ⦃ r => FilterOf value iri resource literal r ⦄ := by
  unfold rule_ir.filter_kind
  apply Aeneas.Std.WP.spec_bind (law value iri)
  intro a hA
  cases a with
  | true =>
    simp only [ite_true, Aeneas.Std.WP.spec_ok]
    exact hA.mp rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have nA : value ≠ iri := fun equal => Bool.false_ne_true (hA.mpr equal)
    apply Aeneas.Std.WP.spec_bind (law value resource)
    intro b hB
    cases b with
    | true =>
      simp only [ite_true, Aeneas.Std.WP.spec_ok]
      exact ⟨nA, hB.mp rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have nB : value ≠ resource := fun equal => Bool.false_ne_true (hB.mpr equal)
      apply Aeneas.Std.WP.spec_bind (law value literal)
      intro c hC
      cases c with
      | true =>
        simp only [ite_true, Aeneas.Std.WP.spec_ok]
        exact ⟨nA, nB, hC.mp rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false, Aeneas.Std.WP.spec_ok]
        exact ⟨nA, nB, fun equal => Bool.false_ne_true (hC.mpr equal)⟩

variable {S : Type} {ids : rule_ir.Ids S K}

/-- Membership of the actual standard HashSet adapter before and after insertion. -/
def InsertLaw (member : S → K → Prop) : Prop :=
  ∀ state current, ids.insert state current ⦃ r =>
    (r.1 = true ↔ ¬ member state current) ∧
    (∀ key, member r.2 key ↔ member state key ∨ key = current) ⦄

theorem fresh_id_correct (same : SlotPlan.EqualityLaw eq) (copy : core.marker.Copy K)
    (member : S → K → Prop) (insertion : InsertLaw (ids := ids) member)
    (before : S) (current empty : K) :
    rule_ir.fresh_id copy eq ids before current empty ⦃ result =>
      (result.1 = true ↔ current ≠ empty ∧ ¬ member before current) ∧
      (∀ key, member result.2 key ↔ member before key ∨ (current ≠ empty ∧ key = current)) ⦄ := by
  unfold rule_ir.fresh_id
  apply Aeneas.Std.WP.spec_bind (same current empty)
  intro isEmpty law
  cases isEmpty with
  | true =>
    have yes := law.mp rfl
    simp [yes]
  | false =>
    have no : current ≠ empty := fun h => Bool.false_ne_true (law.mpr h)
    simp only [Bool.false_eq_true, ite_false]
    apply Aeneas.Std.WP.spec_mono (insertion before current)
    intro r what
    simpa [no] using what

open Lean in
run_cmd do
  for theoremName in [``filter_kind_correct, ``fresh_id_correct] do
    for dependency in ← Lean.collectAxioms theoremName do
      unless dependency ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{theoremName} uses unexpected axiom {dependency}"

end RuleNames
