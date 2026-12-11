module
prelude
public import Expected
import Anneal.MirWp

namespace Proof

open Trusted.MirAst Trusted.MirSemantics Anneal.MirWp

private theorem validArguments {args : List Val}
    (valid : ValidEntryArgs Captured.body_0 args) :
    ∃ s p o : Bool, args = (Spec.call s p o).args := by
  change checkArgsMatch args [.bool, .bool, .bool] = true at valid
  let ⟨_, _, cons₁, h₁, tail₁⟩ := checkArgsMatch_cons_iff.mp valid
  let ⟨_, _, cons₂, h₂, tail₂⟩ := checkArgsMatch_cons_iff.mp tail₁
  let ⟨_, _, cons₃, h₃, tail₃⟩ := checkArgsMatch_cons_iff.mp tail₂
  let ⟨s, bindS⟩ := checkVal_bool_iff.mp h₁
  let ⟨p, bindP⟩ := checkVal_bool_iff.mp h₂
  let ⟨o, bindO⟩ := checkVal_bool_iff.mp h₃
  refine ⟨s, p, o, ?_⟩
  rw [cons₁, cons₂, cons₃, checkArgsMatch_nil_iff.mp tail₃, bindS, bindP, bindO]
  rfl

/-- Reduce the captured MIR for the entire three-Boolean input space. -/
private theorem executes (s p o : Bool) :
    execProg (entryProgForBody Captured.program 0) 40 (Spec.call s p o)
      (fun out => out = Spec.expectedReturn s p o) := by
  cases s <;> cases p <;> cases o <;> rfl

private theorem correctness (s p o : Bool) :
    let entry := entryProgForBody Captured.program 0
    let input := Spec.call s p o
    WellFormed entry input ∧
      SatisfiesPost entry input (fun out => out = Spec.expectedReturn s p o) ∧
      (¬ Diverges entry input) ∧ Behavior entry input (Spec.expectedReturn s p o) := by
  let ⟨safeAndPost, terminates, out, returned, outcome⟩ := wellFormed_and_spec_of_wp
    (entryProgForBody Captured.program 0) (Spec.call s p o) 40
    (fun result => result = Spec.expectedReturn s p o) (wpProg_of_execProg (executes s p o))
  exact ⟨safeAndPost.1, safeAndPost, terminates, outcome ▸ returned⟩

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, fun s p o => (correctness s p o).2⟩
  intro id body found
  cases id with
  | zero =>
      have hBody : Captured.body_0 = body := Option.some.inj found
      subst body
      refine ⟨found, rfl, ?_⟩
      intro args valid _
      let ⟨s, p, o, hArgs⟩ := validArguments valid
      exact hArgs.symm ▸ (correctness s p o).1
  | succ id => cases found

end Proof
