import crates.compiler.src.v4_materialize.JoinProof

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open RuleBinding.Source RuleJoin MaterializationFilters
open scoped Aeneas

namespace RulePivots

/-- Every chosen row comes from the complete relation and at least one
chosen row belongs to the current delta. The witness itself is not enumerated. -/
def DeltaTouched (all delta : List Quad) : List Atom → Slots → Endpoints
  | [], _ => fun _ => False
  | a :: rest, start => fun finish =>
    (∃ q ∈ all, q ∈ delta ∧ ∃ mid, Binds start mid a q ∧
      Reaches (fun _ => all) rest 0 mid finish) ∨
    (∃ q ∈ all, ∃ mid, Binds start mid a q ∧ DeltaTouched all delta rest mid finish)

private theorem congrFrom {dom₁ dom₂ : Domain} (atoms : List Atom)
    (i j : Nat) (start finish : Slots) (same : ∀ k, dom₁ (i + k) = dom₂ (j + k)) :
    Reaches dom₁ atoms i start finish ↔ Reaches dom₂ atoms j start finish := by
  induction atoms generalizing start i j with
  | nil => rfl
  | cons atom rest ih =>
    have here : dom₁ i = dom₂ j := by simpa using same 0
    have further (mid : Slots) : Reaches dom₁ rest (i+1) mid finish ↔
        Reaches dom₂ rest (j+1) mid finish :=
      ih _ _ _ (fun k => by simpa only [Nat.add_assoc] using same (1+k))
    constructor <;> rintro ⟨q, mem, mid, b, rec⟩
    · exact ⟨q, here ▸ mem, mid, b, (further mid).mp rec⟩
    · exact ⟨q, here.symm ▸ mem, mid, b, (further mid).mpr rec⟩

private def atPivot (all delta : List Quad) (pivot : Nat) : Domain :=
  fun n => if n = pivot then delta else all

private theorem firstRest (all delta : List Quad) (i : Nat) (atoms : List Atom)
    (start finish : Slots) :
    Reaches (atPivot all delta i) atoms (i + 1) start finish ↔
      Reaches (fun _ => all) atoms 0 start finish := by
  apply congrFrom
  intro n
  have later : i + 1 + n ≠ i := by omega
  simp [atPivot, later]

/-- Enumerating every legal pivot finds exactly the body solutions touched by
the delta, even if a solution touches it in multiple positions. -/
theorem allPivots_exact (all delta : List Quad) (included : delta ⊆ all)
    (atoms : List Atom) (start finish : Slots) (i : Nat) :
    (∃ k < atoms.length, Reaches (atPivot all delta (i+k)) atoms i start finish) ↔
      DeltaTouched all delta atoms start finish := by
  induction atoms generalizing i start with
  | nil => simp [DeltaTouched]
  | cons atom rest ih =>
    constructor
    · rintro ⟨_ | k, fits, q, mem, mid, binds, reach⟩
      · have added : q ∈ delta := by simpa [atPivot] using mem
        exact .inl ⟨q, included added, added, mid, binds,
          (firstRest all delta i rest mid finish).mp reach⟩
      · have later : i ≠ i + (k + 1) := by omega
        have fit : k < rest.length := by simpa using fits
        have same : i + (k + 1) = i + 1 + k := by omega
        rw [same] at reach
        exact .inr ⟨q, by simpa [atPivot, later] using mem, mid, binds,
          (ih mid (i+1)).mp ⟨k, fit, reach⟩⟩
    · rintro (⟨q, _, added, mid, binds, reach⟩ | ⟨q, mem, mid, binds, reach⟩)
      · refine ⟨0, by simp, q, ?_, mid, binds, ?_⟩
        · simpa [atPivot] using added
        · simpa using (firstRest all delta i rest mid finish).mpr reach
      · obtain ⟨k, fits, restReach⟩ := (ih mid (i+1)).mpr reach
        have later : i ≠ i + (k + 1) := by omega
        have same : i + (k + 1) = i + 1 + k := by omega
        exact ⟨k+1, by simpa using fits, q, by simpa [atPivot, later] using mem,
          mid, binds, same ▸ restReach⟩

/-- The compiled pivot loop covers exactly the legal joins with at least one
row in delta. Equality of output facts is extensional, even if several pivots
produce the same head. The outer frontier update is outside this theorem. -/
theorem all_pivots_readable {S P O : Type}
    {m : relation.BucketStore S U32} {n : relation.BucketStore P RuleRelation.Pair}
    {writer : join.Output O} {contains : O → Quad → Prop}
    {single : S → U32 → List Nat} {pair : P → RuleRelation.Pair → List Nat}
    (singleLaws : RuleRelation.StoreContract m single) (pairLaws : RuleRelation.StoreContract n pair)
    (store : OutputContract writer contains) (h : Atom) (body : Slice Atom) (fs : Slice Entry)
    (env : Slots) (all delta : relation.IndexedRelation S P) (kinds : Slice U8) (before : O)
    (allValid : RuleRelation.Readable single pair all)
    (deltaValid : RuleRelation.Readable single pair delta)
    (program : ProgramValid h body.val fs.val env) (included : delta.rows.val ⊆ all.rows.val) :
    join.all_pivots m n writer h body fs env all delta kinds before ⦃ ret =>
      Post contains before h fs.val kinds (DeltaTouched all.rows.val delta.rows.val body.val env) env ret ⦄ := by
  unfold join.all_pivots
  apply Aeneas.Std.WP.spec_mono (all_pivots_loop_correct singleLaws pairLaws store h body fs env
    all delta kinds before allValid deltaValid program 0#usize)
  rintro ⟨status, after, output⟩ ⟨restored, effects⟩
  refine ⟨restored, effects.congrReach ?_⟩
  intro final
  rw [← allPivots_exact all.rows.val delta.rows.val included body.val env final 0]
  constructor
  · rintro ⟨pivot, _, fits, reach⟩
    have same : atPivot all.rows.val delta.rows.val (0 + pivot.val) = domains all.rows.val delta.rows.val pivot := by
      funext i
      change (if i = 0 + pivot.val then delta.rows.val else all.rows.val) =
        (if i = pivot.val then delta.rows.val else all.rows.val)
      rw [Nat.zero_add]
    exact ⟨pivot.val, fits, by rwa [same]⟩
  · rintro ⟨p, fits, reach⟩
    have cap := Slice.length_ineq body
    have room : p < 2^UScalarTy.Usize.numBits := by
      rw [Usize.max_def, Usize.numBits_def] at cap
      omega
    let pivot : Usize := Usize.ofNatCore p room
    have value : pivot.val = p := Usize.ofNatCore_val_eq room
    refine ⟨pivot, by scalar_tac, by rwa [value], ?_⟩
    have same : domains all.rows.val delta.rows.val pivot = atPivot all.rows.val delta.rows.val (0+p) := by
      funext i
      change (if i = pivot.val then delta.rows.val else all.rows.val) =
        (if i = 0 + p then delta.rows.val else all.rows.val)
      rw [value, Nat.zero_add]
    rwa [same]

theorem all_pivots_correct {S P O : Type}
    {m : relation.BucketStore S U32} {n : relation.BucketStore P RuleRelation.Pair}
    {writer : join.Output O} {contains : O → Quad → Prop}
    {single : S → U32 → List Nat} {pair : P → RuleRelation.Pair → List Nat}
    (singleLaws : RuleRelation.StoreContract m single) (pairLaws : RuleRelation.StoreContract n pair)
    (store : OutputContract writer contains) (h : Atom) (body : Slice Atom) (fs : Slice Entry)
    (env : Slots) (all delta : relation.IndexedRelation S P) (kinds : Slice U8) (before : O)
    (allValid : RuleRelation.WellIndexed single pair all)
    (deltaValid : RuleRelation.WellIndexed single pair delta)
    (program : ProgramValid h body.val fs.val env) (included : delta.rows.val ⊆ all.rows.val) :
    join.all_pivots m n writer h body fs env all delta kinds before ⦃ ret =>
      Post contains before h fs.val kinds (DeltaTouched all.rows.val delta.rows.val body.val env) env ret ⦄ := by
  exact all_pivots_readable singleLaws pairLaws store h body fs env all delta kinds before
    (allValid.for_plan _) (deltaValid.for_plan _) program included

/-- info: 'RulePivots.all_pivots_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms all_pivots_correct

end RulePivots
