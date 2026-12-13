import Lean.Util.CollectAxioms
import Lean.Elab.Command
import crates.compiler.src.v4_materialize.RuleContractProof
import crates.compiler.src.v4_materialize.RuleBatchProof
import crates.compiler.src.v4_materialize.RuleNamesProof

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open ontokiln_compiler.v4_materialize.rule_admission.Admission.Insts

namespace RuleIR.Source

variable {I K S T O E F : Type} {eq : slot_plan.Equality T K} {ids : rule_ir.Ids S K}
  {header : rule_admission.Header I K} {pass : rule_batch.Pass F I O E}
  {member : S → K → Prop} {key : I → K} {size : I → Nat} {convert : I → Except E O}

abbrev Seen (K : Type) := K × (K → Prop)

def remember (member : S → K → Prop) (s : rule_admission.Admission S K T F) : Seen K :=
  (s.empty, member s.seen)

open Classical in
noncomputable def accept (key : I → K) (size : I → Nat) (convert : I → Except E O)
    (s : Seen K) (x : I) : Except (rule_admission.Invalid E) O × Seen K :=
  (if key x ≠ s.1 ∧ ¬ s.2 (key x) then
     if 0 < size x ∧ size x ≤ 16 then
       match convert x with
       | .ok y => .ok y
       | .error e => .error (.Rule e)
     else .error .Arity
   else .error .Id,
   (s.1, fun k => s.2 k ∨ (key x ≠ s.1 ∧ k = key x)))

private theorem admission_correct (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy K)
    (insert : RuleNames.InsertLaw (ids := ids) member)
    (readKey : ∀ x, header.id x ⦃ k => k = key x ⦄)
    (readSize : ∀ x, header.body_len x ⦃ n => n.val = size x ⦄)
    (single : ∀ f x, pass.apply f x ⦃ r => outcome r.1 = convert x ⦄) :
    PassLaw (pass := Ontokiln_compilerV4_materializeRule_batchPassAIOInvalid cp eq ids header pass)
      (remember member) (accept key size convert) := by
  classical
  intro state rule
  simp only [Ontokiln_compilerV4_materializeRule_batchPassAIOInvalid.apply]
  apply Aeneas.Std.WP.spec_bind (readKey rule)
  intro k hk
  subst k
  apply Aeneas.Std.WP.spec_bind (RuleNames.fresh_id_correct same cp member insert state.seen
    (key rule) state.empty)
  rintro ⟨fresh, after⟩ ⟨decision, update⟩
  dsimp only at decision update
  have newSet : member after = fun k =>
      member state.seen k ∨ (key rule ≠ state.empty ∧ k = key rule) :=
    funext fun k => propext (update k)
  simp only [accept, remember, ← decision]
  cases fresh with
  | false => simp [outcome, newSet]
  | true =>
    simp only [ite_true]
    apply Aeneas.Std.WP.spec_bind (readSize rule)
    intro n hn
    apply Aeneas.Std.WP.spec_bind (RuleContract.body_size_correct n)
    intro valid hv
    simp only [← hn, ← hv]
    cases valid with
    | false => simp [outcome, newSet]
    | true =>
      simp only [ite_true]
      apply Aeneas.Std.WP.spec_bind (single state.normalize rule)
      rintro ⟨r, next⟩ hr
      rw [← hr]
      cases r <;> simp [outcome, newSet]

theorem validate_correct (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy K)
    (insert : RuleNames.InsertLaw (ids := ids) member)
    (readKey : ∀ x, header.id x ⦃ k => k = key x ⦄)
    (readSize : ∀ x, header.body_len x ⦃ n => n.val = size x ⦄)
    (single : ∀ f x, pass.apply f x ⦃ r => outcome r.1 = convert x ⦄)
    (xs : Slice I) (initial : S) (empty : K) (t : T) (f : F)
    (fresh : ∀ k, ¬ member initial k) :
    rule_admission.validate cp eq ids header pass xs initial empty t f ⦃ r =>
      contents r = batch (accept key size convert) (empty, fun _ => False) xs.val ⦄ := by
  unfold rule_admission.validate
  apply Aeneas.Std.WP.spec_mono (traverse_correct
    (admission_correct same cp insert readKey readSize single) xs _)
  intro r h
  have blank : member initial = fun _ => False := funext fun k => propext (iff_false_intro (fresh k))
  simpa only [remember, blank] using h

open Lean in
run_cmd do
  for dep in ← Lean.collectAxioms ``validate_correct do
    unless dep ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "validate_correct uses unexpected axiom {dep}"

end RuleIR.Source
