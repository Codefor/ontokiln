import Lean.Util.CollectAxioms
import Lean.Elab.Command
import RuleRust
import crates.compiler.src.v4_materialize.rule_ir

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas

namespace RuleIR.Source

variable {I O E S F : Type} {pass : rule_batch.Pass F I O E}

def outcome {A B : Type} : core.result.Result A B → Except B A
  | .Ok x => .ok x
  | .Err e => .error e

def contents : core.result.Result (alloc.vec.Vec O) E → Except E (List O)
  | .Ok v => .ok v.val
  | .Err e => .error e

/-- Only a single callback is a premise. Its state can remember earlier IDs.
    No ordering, error propagation or completeness premise on the traversal. -/
def PassLaw (view : F → S) (action : S → I → Except E O × S) : Prop :=
  ∀ f x, pass.apply f x ⦃ r => (outcome r.1, view r.2) = action (view f) x ⦄

private theorem traverse_loop_correct {view : F → S} {action : S → I → Except E O × S}
    (law : PassLaw (pass := pass) view action) (xs : Slice I) (f : F)
    (out : alloc.vec.Vec O) (i : Usize)
    (room : out.val.length + (xs.val.drop i.val).length ≤ Usize.max) :
    rule_batch.traverse_loop pass xs f out i ⦃ r =>
      contents r = (batch action (view f) (xs.val.drop i.val)).map (out.val ++ ·) ⦄ := by
  rw [rule_batch.traverse_loop.eq_def]
  dsimp only
  split
  · have fits : i.val < xs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits] at room ⊢
    simp only [List.length_cons] at room
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec xs i fits)
    intro x read
    rw [← read, batch]
    apply Aeneas.Std.WP.spec_bind (law f x)
    rintro ⟨answer, next⟩ observed
    rw [← observed]
    cases answer with
    | Err e => simp [contents, outcome, Except.map]
    | Ok y =>
      simp only [outcome]
      apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec out y (by omega))
      intro longer appended
      step as ⟨j, advanced⟩
      apply Aeneas.Std.WP.spec_mono (traverse_loop_correct law xs next longer j (by
        rw [appended, advanced]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega))
      intro result valid
      rw [valid, advanced, appended]
      cases batch action (view next) (xs.val.drop (i.val + 1)) <;> simp [Except.map]
  · have past : xs.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp [contents, batch, Except.map]
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

theorem traverse_correct {view : F → S} {action : S → I → Except E O × S}
    (law : PassLaw (pass := pass) view action) (xs : Slice I) (f : F) :
    rule_batch.traverse pass xs f ⦃ r => contents r = batch action (view f) xs.val ⦄ := by
  have zero : (0#usize).val = 0 := by decide
  have empty : (alloc.vec.Vec.new O).val = [] := rfl
  unfold rule_batch.traverse
  apply Aeneas.Std.WP.spec_mono (traverse_loop_correct law xs f _ 0#usize (by simp [empty, zero]))
  intro r h
  rw [h, zero, List.drop_zero, empty]
  cases batch action (view f) xs.val <;> simp [Except.map]

open Lean in
run_cmd do
  for n in [``traverse_correct, ``batch_length] do
    for dep in ← Lean.collectAxioms n do
      unless dep ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {dep}"

end RuleIR.Source
