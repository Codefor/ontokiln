import Lean.Util.CollectAxioms
import Lean.Elab.Command
import crates.compiler.src.v4_materialize.RuleContractProof
import crates.compiler.src.v4_materialize.RuleIRProof

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas

namespace RuleIR.Source

variable {K P O E C T : Type} {codec : rule_text.Codec C K P O E}
variable {eq : slot_plan.Equality T K}

def accepted {A B : Type} : core.result.Result A B → Option A
  | .Ok x => some x
  | .Err _ => none

structure Lexicon (K P O : Type) where
  bytes : K → List U8
  copy : K → O
  parse : K → Option P
  kind : P → Kind
  emit : P → O

/-- The codec contract concerns primitive operations only. In particular,
    it does not assume that the parsed term reaches the right column. -/
structure CodecLaw (l : Lexicon K P O) : Prop where
  bytes : ∀ k, codec.bytes k ⦃ b => b.val = l.bytes k ⦄
  copy : ∀ k, codec.copy k ⦃ x => x = l.copy k ⦄
  parse : ∀ k, codec.parse k ⦃ r => accepted r = l.parse k ⦄
  kind : ∀ t, codec.kind t ⦃ tag => tagOf tag = l.kind t ⦄
  emit : ∀ t, codec.emit t ⦃ x => x = l.emit t ⦄

variable {l : Lexicon K P O}

open Classical in
noncomputable def spelling (l : Lexicon K P O) (d x : K) : Spelling K :=
  if x = d then .physicalDefault
  else if RuleContract.Name (l.bytes x) then .variable x
  else if (l.bytes x)[0]? = some 63#u8 then .malformedVariable
  else .rdf x

noncomputable def field (l : Lexicon K P O) (d : K) (p : Place) (x : K) :=
  canonical l.copy d l.parse l.kind l.emit p (spelling l d x)

private theorem starts_correct (b : Slice U8) :
    rule_text.starts_variable b ⦃ yes => yes = true ↔ b.val[0]? = some 63#u8 ⦄ := by
  cases h : b.val <;> simp [rule_text.starts_variable, Slice.length, Slice.index_usize, h]

theorem normalize_correct (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy K)
    (law : CodecLaw (codec := codec) l) (p : rule_ir.Place) (x d : K) :
    rule_text.normalize cp eq codec p x d ⦃ r => accepted r = field l d (placeOf p) x ⦄ := by
  classical
  unfold rule_text.normalize field spelling
  apply Aeneas.Std.WP.spec_bind (same x d)
  intro isD hd
  cases isD with
  | true =>
    simp only [hd.mp rfl, ite_true, canonical]
    apply Aeneas.Std.WP.spec_bind (default_correct p)
    intro valid hv
    cases valid with
    | true =>
      simp only [hv.mp rfl, ite_true]
      apply Aeneas.Std.WP.spec_bind (law.copy d)
      intro y hy
      simp [accepted, hy]
    | false => simp [accepted, ← hv]
  | false =>
    simp only [← hd, Bool.false_eq_true, ite_false]
    apply Aeneas.Std.WP.spec_bind (law.bytes x)
    intro b hb
    rw [← hb]
    apply Aeneas.Std.WP.spec_bind (RuleContract.variable_name_correct b)
    intro variableOk hv
    cases variableOk with
    | true =>
      simp only [hv.mp rfl, ite_true, canonical]
      apply Aeneas.Std.WP.spec_bind (law.copy x)
      intro y hy
      simp [accepted, hy]
    | false =>
      simp only [← hv, Bool.false_eq_true, ite_false]
      apply Aeneas.Std.WP.spec_bind (starts_correct b)
      intro marked hm
      cases marked with
      | true => simp [accepted, hm.mp rfl, canonical]
      | false =>
        simp only [← hm, Bool.false_eq_true, ite_false, canonical]
        apply Aeneas.Std.WP.spec_bind (law.parse x)
        intro parsed hParsed
        rw [← hParsed]
        cases parsed with
        | Err e => simp [accepted]
        | Ok term =>
          simp only [accepted, Option.bind_some]
          apply Aeneas.Std.WP.spec_bind (law.kind term)
          intro tag hk
          rw [← hk]
          apply Aeneas.Std.WP.spec_bind (constant_correct p tag)
          intro allowed ha
          cases allowed with
          | false =>
            simp only [← ha, Bool.false_eq_true, ite_false]
            cases p <;> simp
          | true =>
            simp only [ha.mp rfl, ite_true]
            apply Aeneas.Std.WP.spec_bind (law.emit term)
            intro text emitted
            simp [emitted]

open Classical in
theorem token_correct (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy K)
    (law : CodecLaw (codec := codec) l) (x d : K) :
    rule_text.token cp eq codec x d ⦃ t => t =
      if x = d then .Default
      else if RuleContract.Name (l.bytes x) then .Variable x else .Constant x ⦄ := by
  unfold rule_text.token
  apply Aeneas.Std.WP.spec_bind (same x d)
  intro yes h
  cases yes with
  | true => simp [h.mp rfl]
  | false =>
    simp only [← h, Bool.false_eq_true, ite_false]
    apply Aeneas.Std.WP.spec_bind (law.bytes x)
    intro bytes hb
    apply Aeneas.Std.WP.spec_bind (RuleContract.variable_name_correct bytes)
    intro valid hv
    rw [← hb, ← hv]
    cases valid <;> simp

private theorem atIndex (a : Array K 4#usize) (d : K) (i : Usize) (hi : i.val < 4) :
    Array.index_usize a i = .ok (a.val[i.val]?.getD d) := by
  have bound : i.val < a.val.length := by simpa using hi
  simp [Array.index_usize, List.getElem?_eq_getElem bound]

local macro "finishRow" : tactic => `(tactic|
  (simp [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame, accepted, Array.make]
   <;> rfl))

set_option maxHeartbeats 800000 in
theorem row_correct (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy K)
    (law : CodecLaw (codec := codec) l) (a : Array K 4#usize) (d : K) :
    rule_text.row cp eq codec a d ⦃ r => (accepted r).map (·.val) =
      [field l d .graph (a.val[0]?.getD d), field l d .subject (a.val[1]?.getD d),
       field l d .predicate (a.val[2]?.getD d), field l d .object (a.val[3]?.getD d)].mapM id ⦄ := by
  unfold rule_text.row
  simp only [atIndex a d _ (by decide : (0#usize).val < 4),
    atIndex a d _ (by decide : (1#usize).val < 4),
    atIndex a d _ (by decide : (2#usize).val < 4),
    atIndex a d _ (by decide : (3#usize).val < 4), Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind (normalize_correct same cp law .Graph _ d)
  intro g hg
  change accepted g = field l d .graph (a.val[0]?.getD d) at hg
  rw [← hg]
  cases g with
  | Err e => finishRow
  | Ok g =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    apply Aeneas.Std.WP.spec_bind (normalize_correct same cp law .Subject _ d)
    intro s hs
    change accepted s = field l d .subject (a.val[1]?.getD d) at hs
    rw [← hs]
    cases s with
    | Err e => finishRow
    | Ok s =>
      simp only [Aeneas.Std.bind_ok]
      apply Aeneas.Std.WP.spec_bind (normalize_correct same cp law .Predicate _ d)
      intro p hp
      change accepted p = field l d .predicate (a.val[2]?.getD d) at hp
      rw [← hp]
      cases p with
      | Err e => finishRow
      | Ok p =>
        simp only [Aeneas.Std.bind_ok]
        apply Aeneas.Std.WP.spec_bind (normalize_correct same cp law .Object _ d)
        intro o ho
        change accepted o = field l d .object (a.val[3]?.getD d) at ho
        rw [← ho]
        cases o <;> finishRow

open Lean in
run_cmd do
  for n in [``row_correct, ``normalize_correct, ``token_correct] do
    for dep in ← Lean.collectAxioms n do
      unless dep ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {dep}"

end RuleIR.Source
