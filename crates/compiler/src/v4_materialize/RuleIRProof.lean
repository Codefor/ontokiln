import crates.compiler.src.v4_materialize.rule_ir
import crates.compiler.src.v4_materialize.SlotPlanProof

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas

namespace RuleIR.Source

theorem frame_correct {K : Type} (copy : core.marker.Copy K) (terms : Slice K) (default : K) :
    rule_ir.frame copy terms default ⦃ answer => Framed default terms.val (answer.map (·.val)) ⦄ := by
  rcases h : terms.val with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩
  all_goals simp [rule_ir.frame, Slice.len, Slice.index_usize, h, Framed, Array.make]

def placeOf : rule_ir.Place → Place
  | .Graph => .graph
  | .Subject => .subject
  | .Predicate => .predicate
  | .Object => .object

def tagOf (x : U8) : Kind :=
  if x = 73#u8 then .iri else if x = 76#u8 then .literal
  else if x = 66#u8 then .blank else .other

theorem default_correct (place : rule_ir.Place) :
    rule_ir.allows_default place ⦃ yes => yes = true ↔ LexicalDefault (placeOf place) ⦄ := by
  cases place <;> simp [rule_ir.allows_default, LexicalDefault, placeOf]

theorem constant_correct (place : rule_ir.Place) (tag : U8) :
    rule_ir.allows_constant place tag ⦃ yes => yes = true ↔ Accepts (placeOf place) (tagOf tag) ⦄ := by
  by_cases hi : tag = 73#u8 <;> by_cases hl : tag = 76#u8 <;> by_cases hb : tag = 66#u8 <;>
    cases place <;> simp [rule_ir.allows_constant, Accepts, placeOf, tagOf, hi, hl, hb]

variable {K E D : Type} {eq : slot_plan.Equality E K} {vocab : rule_ir.Vocabulary D K}

/-- The standard map adapter is a boundary, not an axiom about Rust field order. -/
def DictionaryLaw (dict : D) (model : K → Option U32) : Prop :=
  ∀ key, vocab.id dict key ⦃ result => result = model key ⦄

def Encodes (table : List K) (model : K → Option U32) (default : U32) :
    rule_ir.Token K → Option binding.Cell → Prop
  | .Default, result => result = some (.Fixed default)
  | .Constant word, result => result = (model word).map binding.Cell.Fixed
  | .Variable word, result => ∃ slot : Option Usize,
      SlotPlan.Lookup table word 0 slot ∧ result = slot.map binding.Cell.Var

private theorem encode_cell_correct (same : SlotPlan.EqualityLaw eq) (copy : core.marker.Copy K)
    (dict : D) (model : K → Option U32) (lookup : DictionaryLaw (vocab := vocab) dict model)
    (slots : Slice K) (token : rule_ir.Token K) (default : U32) :
    rule_ir.encode_cell copy eq vocab dict slots token default ⦃ result =>
      Encodes slots.val model default token result ⦄ := by
  unfold rule_ir.encode_cell
  cases token with
  | Default => simp [Encodes]
  | Variable symbol =>
    apply Aeneas.Std.WP.spec_bind (SlotPlan.find_correct same copy slots symbol)
    intro hit valid
    cases hit <;> rw [Aeneas.Std.WP.spec_ok] <;> exact ⟨_, valid, rfl⟩
  | Constant key =>
    apply Aeneas.Std.WP.spec_bind (lookup key)
    intro id evidence
    cases id <;> rw [Aeneas.Std.WP.spec_ok] <;> simp [Encodes, ← evidence]

private def atColumn (atom : Array (rule_ir.Token K) 4#usize) (i : Nat) : rule_ir.Token K :=
  atom.val[i]?.getD .Default

private theorem column_read (atom : Array (rule_ir.Token K) 4#usize) (i : Usize) (fits : i.val < 4) :
    Array.index_usize atom i = .ok (atColumn atom i.val) := by
  have hi : i.val < atom.val.length := by simpa using fits
  simp [Array.index_usize, atColumn, List.getElem?_eq_getElem hi]

/-- For each GSPO coordinate, its corresponding token determines its encoded
cell. A missing dictionary key or variable slot makes the entire atom absent. -/
def AtomEncoding (table : List K) (model : K → Option U32) (default : U32)
    (atom : Array (rule_ir.Token K) 4#usize) (answer : Option (List binding.Cell)) : Prop :=
  ∃ (g s p o : Option binding.Cell),
    Encodes table model default (atColumn atom 0) g ∧
    Encodes table model default (atColumn atom 1) s ∧
    Encodes table model default (atColumn atom 2) p ∧
    Encodes table model default (atColumn atom 3) o ∧
    answer = [g, s, p, o].mapM id

theorem encode_atom_correct (same : SlotPlan.EqualityLaw eq) (copy : core.marker.Copy K)
    (dict : D) (model : K → Option U32) (lookup : DictionaryLaw (vocab := vocab) dict model)
    (slots : Slice K) (atom : Array (rule_ir.Token K) 4#usize) (default : U32) :
    rule_ir.encode_atom copy eq vocab dict slots atom default ⦃ answer =>
      AtomEncoding slots.val model default atom (answer.map (·.val)) ⦄ := by
  unfold rule_ir.encode_atom
  simp only [column_read _ _ (by decide : (0#usize).val < 4),
    column_read _ _ (by decide : (1#usize).val < 4),
    column_read _ _ (by decide : (2#usize).val < 4),
    column_read _ _ (by decide : (3#usize).val < 4), Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind (encode_cell_correct same copy dict model lookup slots _ default)
  intro g hG
  apply Aeneas.Std.WP.spec_bind (encode_cell_correct same copy dict model lookup slots _ default)
  intro s hS
  apply Aeneas.Std.WP.spec_bind (encode_cell_correct same copy dict model lookup slots _ default)
  intro p hP
  apply Aeneas.Std.WP.spec_bind (encode_cell_correct same copy dict model lookup slots _ default)
  intro o hO
  cases g <;> cases s <;> cases p <;> cases o <;> rw [Aeneas.Std.WP.spec_ok] <;>
    exact ⟨_, _, _, _, hG, hS, hP, hO, rfl⟩

/-- info: 'RuleIR.Source.frame_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms frame_correct

/-- info: 'RuleIR.Source.default_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms default_correct

/-- info: 'RuleIR.Source.constant_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms constant_correct

/-- info: 'RuleIR.Source.encode_atom_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms encode_atom_correct

end RuleIR.Source
