import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ShaclRust
import src.shacl.RdfValidation
import src.shacl.RdfNested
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

open RDF.Validation.Nested (collect)

private theorem tally_loop
    (stepLaw : ∀ f t, api.test f t ⦃ p => (answer p.1, state p.2) = evaluate (state f) t ⦄)
    (xs : Slice T) (first : Bool) (f : F) (i acc : Usize) (bounded : acc.val ≤ i.val) :
    constraints.scan_loop api xs first f i acc ⦃ r =>
      count r.1 = (tally evaluate first (state f) (xs.val.drop i.val)).map (acc.val + ·) ∧
      (first = false → state r.2 = (collect evaluate (state f) (xs.val.drop i.val)).2) ⦄ := by
  rw [constraints.scan_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < xs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, tally, collect]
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
        rw [advanced] at h
        exact h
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
          rw [advanced, increment] at h
          refine ⟨?_,h.2 rfl⟩
          rw [h.1]
          cases tally evaluate false (state next) (xs.val.drop (i.val + 1)) <;>
            simp [Except.map]
          omega
  · have done : xs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le done, tally, collect, count, Except.map]
termination_by xs.val.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem scan_correct
    (stepLaw : ∀ f t, api.test f t ⦃ p => (answer p.1, state p.2) = evaluate (state f) t ⦄)
    (xs : Slice T) (f : F) :
    constraints.scan api xs false f ⦃ r =>
      count r.1 = tally evaluate false (state f) xs.val ∧
      state r.2 = (collect evaluate (state f) xs.val).2 ⦄ := by
  apply Aeneas.Std.WP.spec_mono (tally_loop stepLaw xs false f 0#usize 0#usize le_rfl)
  intro r h
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero] at h
  refine ⟨?_,h.2 trivial⟩
  rw [h.1]
  cases tally evaluate false (state f) xs.val <;> simp [Except.map]

theorem tally_correct
    (stepLaw : ∀ f t, api.test f t ⦃ p => (answer p.1, state p.2) = evaluate (state f) t ⦄)
    (xs : Slice T) (first : Bool) (f : F) :
    constraints.tally api xs first f ⦃ r => count r = tally evaluate first (state f) xs.val ⦄ := by
  unfold constraints.tally
  apply Aeneas.Std.WP.spec_bind (tally_loop stepLaw xs first f 0#usize 0#usize le_rfl)
  rintro ⟨r,next⟩ h
  change Aeneas.Std.Result.ok r ⦃ v => count v = tally evaluate first (state f) xs.val ⦄
  rw [Aeneas.Std.WP.spec_ok]
  rw [h.1]
  simp only [show (0#usize).val = 0 from rfl, List.drop_zero]
  cases tally evaluate first (state f) xs.val <;> simp [Except.map]

private theorem tally_all (test : T → Option Bool)
    (agrees : ∀ s x, (evaluate s x).1.toOption = test x) (s : S) (xs : List T) :
    (tally evaluate false s xs).toOption.map (· == 0) =
      (xs.mapM test).map (fun bs => !(bs.any id)) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    have a := agrees s x
    rw [tally, List.mapM_cons, ← a]
    cases h : evaluate s x with
    | mk result next =>
      cases result with
      | error => rfl
      | ok b =>
        have tail := ih next
        cases t : tally evaluate false next xs <;> cases l : xs.mapM test <;>
          cases b <;> simp [t, l, Except.toOption, Except.map] at tail ⊢; simp_all

/-- A callback may change its private state but must implement the same
partial conformance test. No order, success or early-exit premise. -/
theorem qualifies_correct
    (stepLaw : ∀ f t, api.test f t ⦃ p => (answer p.1, state p.2) = evaluate (state f) t ⦄)
    (test : T → Option Bool) (agrees : ∀ s x, (evaluate s x).1.toOption = test x)
    (passed : Bool) (xs : Slice T) (f : F) :
    constraints.qualifies api passed xs f ⦃ r =>
      (answer r).toOption = RDF.Validation.qualifies passed xs.val test ⦄ := by
  unfold constraints.qualifies
  apply Aeneas.Std.WP.spec_bind (tally_correct stepLaw xs false f)
  intro result h
  have all := tally_all test agrees (state f) xs.val
  rw [← h] at all
  cases result with
  | Err e =>
    cases l : xs.val.mapM test <;> simp [count, Except.toOption, l] at all
    simp [answer, Except.toOption, RDF.Validation.qualifies, l]
  | Ok n =>
    cases l : xs.val.mapM test with
    | none => simp [count, Except.toOption, l] at all
    | some bs =>
      simp only [count, Except.toOption, l, Option.map_some, Option.some.injEq] at all
      cases passed <;> simp [answer, Except.toOption, RDF.Validation.qualifies, l,
        constraints.failed, ← all]
      apply Bool.eq_iff_iff.mpr
      simp [UScalar.eq_equiv]

open Lean in
run_cmd do
  for n in [``logical_correct, ``bound_correct, ``declaration_correct, ``violation_correct,
      ``tally_correct, ``qualifies_correct] do
    for ax in ← Lean.collectAxioms n do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {ax}"

end Constraints.Source
