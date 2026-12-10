import RuleRust

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas

namespace SlotPlan

variable {K E : Type} {eq : slot_plan.Equality E K} {copy : core.marker.Copy K}

def EqualityLaw (eq : slot_plan.Equality E K) : Prop :=
  ∀ a b, eq.same a b ⦃ yes => yes = true ↔ a = b ⦄

def Lookup (table : List K) (key : K) (start : Nat) (answer : Option Usize) : Prop :=
  match answer with
  | none => ∀ j, start ≤ j → table[j]? ≠ some key
  | some i => start ≤ i.val ∧ table[i.val]? = some key ∧
      ∀ j, start ≤ j → j < i.val → table[j]? ≠ some key

private theorem find_loop_correct (law : EqualityLaw eq) (slots : Slice K) (key : K) (i : Usize) :
    slot_plan.find_loop eq slots key i ⦃ answer => Lookup slots.val key i.val answer ⦄ := by
  rw [slot_plan.find_loop.eq_def]
  dsimp only
  split
  · rename_i more
    have fits : i.val < slots.val.length := by scalar_tac
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec slots i fits)
    intro current read
    apply Aeneas.Std.WP.spec_bind (law current key)
    intro equal h
    cases equal with
    | true =>
      change (Result.ok (some i)) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      refine ⟨by omega, ?_, fun j le lt => (by omega : False).elim⟩
      rw [List.getElem?_eq_getElem fits, ← read, h.mp rfl]
    | false =>
      change (do let j ← i + 1#usize; slot_plan.find_loop eq slots key j) ⦃ _ ⦄
      step as ⟨next, advanced⟩
      apply Aeneas.Std.WP.spec_mono (find_loop_correct law slots key next)
      intro answer after
      have notHere : slots.val[i.val]? ≠ some key := by
        intro someEq
        rw [List.getElem?_eq_getElem fits, ← read] at someEq
        exact Bool.false_ne_true (h.mpr (Option.some.inj someEq))
      cases answer with
      | none =>
        intro j lower
        by_cases same : j = i.val
        · rwa [same]
        · exact after j (by omega)
      | some hit =>
        obtain ⟨past, found, before⟩ := after
        refine ⟨by omega, found, ?_⟩
        intro j lower upper
        by_cases same : j = i.val
        · rwa [same]
        · exact before j (by omega) upper
  · rename_i done
    rw [Aeneas.Std.WP.spec_ok]
    intro j lower
    have out : slots.val.length ≤ j := by scalar_tac
    simp [List.getElem?_eq_none out]
termination_by slots.val.length - i.val
decreasing_by scalar_decr_tac

theorem find_correct (law : EqualityLaw eq) (copy : core.marker.Copy K) (slots : Slice K) (key : K) :
    slot_plan.find copy eq slots key ⦃ answer => Lookup slots.val key 0 answer ⦄ := by
  have zero : (0#usize).val = 0 := by decide
  simpa only [slot_plan.find, zero] using find_loop_correct law slots key 0#usize

private theorem absent {K : Type} (xs : List K) (key : K) (answer : Option Usize)
    (observed : Lookup xs key 0 answer) : answer = none ↔ key ∉ xs := by
  cases answer with
  | none =>
    refine ⟨fun _ found => ?_, fun _ => rfl⟩
    obtain ⟨pos, hit⟩ := List.mem_iff_getElem?.mp found
    exact observed pos (Nat.zero_le _) hit
  | some i =>
    constructor
    · intro h; contradiction
    · intro h; exact (h (List.mem_iff_getElem?.mpr ⟨i.val, observed.2.1⟩)).elim

/-- Mathematical allocation, stable under repeated references. -/
noncomputable def add (symbol : K) (table : List K) : List K :=
  open Classical in if symbol ∈ table then table else table ++ [symbol]

noncomputable def assign (names initial : List K) : List K :=
  names.foldl (fun table symbol => add symbol table) initial

private theorem allocate_loop_correct (law : EqualityLaw eq) (copy : core.marker.Copy K)
    (names : Slice K) (slots : alloc.vec.Vec K) (i : Usize)
    (room : slots.val.length + (names.val.drop i.val).length ≤ Usize.max) :
    slot_plan.allocate_loop copy eq names slots i ⦃ result =>
      result.val = assign (names.val.drop i.val) slots.val ⦄ := by
  classical
  rw [slot_plan.allocate_loop.eq_def]
  dsimp only
  split
  · rename_i more
    have fits : i.val < names.val.length := by scalar_tac
    have atHead := List.drop_eq_getElem_cons fits
    rw [atHead] at room ⊢
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec names i fits)
    intro symbol read
    rw [← read] at room ⊢
    apply Aeneas.Std.WP.spec_bind (find_correct law copy (alloc.vec.Vec.deref slots) symbol)
    intro answer looked
    have absence := absent slots.val symbol answer (by simpa [alloc.vec.Vec.deref] using looked)
    have append :
        (if core.option.Option.is_none answer then alloc.vec.Vec.push slots symbol else Result.ok slots) ⦃ r =>
        r.val = add symbol slots.val ∧ r.val.length ≤ slots.val.length + 1 ⦄ := by
      cases answer with
      | none =>
        simp only [core.option.Option.is_none]
        apply Aeneas.Std.WP.spec_mono (alloc.vec.Vec.push_spec slots symbol (by
          simp only [List.length_cons] at room
          omega))
        intro r h
        exact ⟨by simpa [add, absence.mp rfl] using h, by simp [h]⟩
      | some n =>
        have old : symbol ∈ slots.val := by
          by_contra no
          cases absence.mpr no
        simp [core.option.Option.is_none, add, old]
    apply Aeneas.Std.WP.spec_bind append
    intro afterward ⟨correct, grew⟩
    step as ⟨next, advanced⟩
    rw [← advanced] at room ⊢
    apply Aeneas.Std.WP.spec_mono (allocate_loop_correct law copy names afterward next (by
      simp only [List.length_cons] at room
      omega))
    intro result exactList
    rw [exactList, correct]
    rfl
  · rename_i done
    have complete : names.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le complete]
    simp [assign]
termination_by names.val.length - i.val
decreasing_by scalar_decr_tac

theorem allocate_correct (law : EqualityLaw eq) (copy : core.marker.Copy K) (names : Slice K) :
    slot_plan.allocate copy eq names ⦃ result => result.val = assign names.val [] ⦄ := by
  unfold slot_plan.allocate
  have zero : (0#usize).val = 0 := by decide
  have empty : (alloc.vec.Vec.new K).val = [] := rfl
  apply Aeneas.Std.WP.spec_mono (allocate_loop_correct law copy names _ 0#usize (by simp [empty, zero]))
  intro r eq
  simpa only [zero, List.drop_zero, empty] using eq

private theorem add_once (x : K) (table : List K) (h : table.Nodup) :
    (add x table).Nodup ∧ (∀ k, k ∈ add x table ↔ k ∈ table ∨ k = x) := by
  classical
  by_cases present : x ∈ table
  · refine ⟨by simp [add, present, h], fun k => ?_⟩
    simp only [add, present, ite_true]
    exact ⟨Or.inl, fun yes => yes.elim id (fun same => same ▸ present)⟩
  · rw [add, ite_eq_right present]
    refine ⟨List.nodup_append.mpr ⟨h, by simp, ?_⟩, fun _ => by simp⟩
    intro a inc b on same
    have eq : b = x := List.mem_singleton.mp on
    rw [eq] at same
    exact present (same ▸ inc)

theorem allocation_set (names initial : List K) (distinct : initial.Nodup) :
    (assign names initial).Nodup ∧ (∀ k, k ∈ assign names initial ↔ k ∈ initial ∨ k ∈ names) := by
  induction names generalizing initial with
  | nil => simp [assign, distinct]
  | cons x rest ih =>
    have h := add_once x initial distinct
    obtain ⟨nd, eq⟩ := ih (add x initial) h.1
    refine ⟨nd, fun k => ?_⟩
    change k ∈ assign rest (add x initial) ↔ _
    simp only [eq, h.2, List.mem_cons, or_assoc]

/-- info: 'SlotPlan.find_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms find_correct

/-- info: 'SlotPlan.allocate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms allocate_correct

/-- info: 'SlotPlan.allocation_set' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms allocation_set

end SlotPlan
