import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ShaclRust
import src.shacl.constraints

open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas

namespace Constraints.Source

def logical : constraints.Logical → Logical
  | .Any => .any
  | .All => .all
  | .ExactlyOne => .exactlyOne
  | .None => .none

theorem logical_correct (k : constraints.Logical) (n passed : Usize) :
    constraints.failed k n passed ⦃ bad => bad = true ↔
      ¬satisfied (logical k) n.val passed.val ⦄ := by
  cases k <;> simp [constraints.failed, logical, satisfied]
  constructor <;> intro h <;> scalar_tac

theorem bound_correct (minimum : Bool) (count bound : U64) :
    constraints.outside minimum count bound ⦃ bad => bad = true ↔
      ¬within minimum count.val bound.val ⦄ := by
  cases minimum <;> simp [constraints.outside, within]

def form : constraints.Form → Form
  | .Ask => .ask
  | .Select => .select

theorem declaration_correct (a s : Usize) :
    constraints.declaration a s ⦃ r => r.map form = declaration a.val s.val ⦄ := by
  unfold constraints.declaration declaration
  split <;> split <;> simp_all [form]

theorem violation_correct (k : constraints.Form) (answer : Option Bool) (rows : Usize) :
    constraints.violation k answer rows ⦃ r => r = violation (form k) answer rows.val ⦄ := by
  cases k <;> cases answer <;> simp [constraints.violation, form, violation]

variable {T F S E : Type} {api : constraints.Check F T E} {state : F → S}
    {evaluate : S → T → Except E Bool × S}

def answer : core.result.Result Bool E → Except E Bool
  | .Ok b => .ok b
  | .Err e => .error e

def count : core.result.Result Usize E → Except E Nat
  | .Ok n => .ok n.val
  | .Err e => .error e

private theorem tally_loop
    (stepLaw : ∀ f t, api.test f t ⦃ p => (answer p.1, state p.2) = evaluate (state f) t ⦄)
    (xs : Slice T) (first : Bool) (f : F) (i acc : Usize) (bounded : acc.val ≤ i.val) :
    constraints.tally_loop api xs first f i acc ⦃ r =>
      count r = (tally evaluate first (state f) (xs.val.drop i.val)).map (acc.val + ·) ⦄ := by
  rw [constraints.tally_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < xs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, tally]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec xs i inside)
    intro t same
    rw [← same]
    apply Aeneas.Std.WP.spec_bind (stepLaw f t)
    rintro ⟨result, next⟩ observed
    rw [← observed]
    cases result with
    | Err => simp [answer, count, Except.map]
    | Ok b =>
      cases b with
      | false =>
        simp [answer]
        step as ⟨j, advanced⟩
        apply Aeneas.Std.WP.spec_mono (tally_loop stepLaw xs first next j acc (by omega))
        intro r h
        rw [h, advanced]
      | true =>
        simp [answer]
        step as ⟨more, increment⟩
        cases first with
        | true => simp [count, Except.map, increment]
        | false =>
          simp
          step as ⟨j, advanced⟩
          apply Aeneas.Std.WP.spec_mono (tally_loop stepLaw xs false next j more (by omega))
          intro r h
          rw [h, advanced, increment]
          cases tally evaluate false (state next) (xs.val.drop (i.val + 1)) <;>
            simp [Except.map]
          omega
  · have done : xs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le done, tally, count, Except.map]
termination_by xs.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem tally_correct
    (stepLaw : ∀ f t, api.test f t ⦃ p => (answer p.1, state p.2) = evaluate (state f) t ⦄)
    (xs : Slice T) (first : Bool) (f : F) :
    constraints.tally api xs first f ⦃ r => count r = tally evaluate first (state f) xs.val ⦄ := by
  apply Aeneas.Std.WP.spec_mono (tally_loop stepLaw xs first f 0#usize 0#usize le_rfl)
  intro r h
  rw [h]
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero]
  cases tally evaluate first (state f) xs.val <;> simp [Except.map]

open Lean in
run_cmd do
  for n in [``logical_correct, ``bound_correct, ``declaration_correct, ``violation_correct,
      ``tally_correct] do
    for ax in ← Lean.collectAxioms n do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {ax}"

end Constraints.Source
