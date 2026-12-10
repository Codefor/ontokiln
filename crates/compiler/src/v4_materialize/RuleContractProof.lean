import crates.compiler.src.v4_materialize.SaturationProof

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RuleBinding.Source (Atom)
open RuleRound (ValidRule initialSlots)

namespace RuleContract

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

def NameByte (b : U8) : Prop :=
  (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122) ∨
    (48 ≤ b.val ∧ b.val ≤ 57) ∨ b.val = 95

def Name (bytes : List U8) : Prop :=
  2 ≤ bytes.length ∧ bytes[0]? = some 63#u8 ∧ ∀ b ∈ bytes.drop 1, NameByte b

private theorem ascii_correct (b : U8) :
    rule_contract.ascii_alphanumeric b ⦃ r => r = true ↔
      (65 ≤ b.val ∧ b.val ≤ 90) ∨ (97 ≤ b.val ∧ b.val ≤ 122) ∨
        (48 ≤ b.val ∧ b.val ≤ 57) ⦄ := by
  unfold rule_contract.ascii_alphanumeric
  repeat (first | split | (simp only [Aeneas.Std.WP.spec_ok, Bool.true_eq, Bool.false_eq_true]; scalar_tac))

private theorem name_byte_correct (b : U8) :
    rule_contract.name_byte b ⦃ r => r = true ↔ NameByte b ⦄ := by
  unfold rule_contract.name_byte
  apply Aeneas.Std.WP.spec_bind (ascii_correct b)
  intro yes evidence
  cases yes with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Aeneas.Std.WP.spec_ok, NameByte, decide_eq_true_eq, UScalar.eq_equiv]
    scalar_tac
  | true =>
    change (Result.ok true) ⦃ _ ⦄
    rw [Aeneas.Std.WP.spec_ok]
    refine ⟨fun _ => ?_, fun _ => rfl⟩
    rcases evidence.mp rfl with first | second | third
    · exact .inl first
    · exact .inr (.inl second)
    · exact .inr (.inr (.inl third))

def CellFits (slots : Usize) : binding.Cell → Prop
  | .Fixed _ => True
  | .Var i => i.val < slots.val

def AtomFits (slots : Usize) (atom : Atom) : Prop := ∀ c ∈ atom.val, CellFits slots c

def Binds (body : List Atom) (slot : Usize) : Prop :=
  ∃ atom ∈ body, binding.Cell.Var slot ∈ atom.val

def CellBound (body : List Atom) : binding.Cell → Prop
  | .Fixed _ => True
  | .Var i => Binds body i

def WellFormed (r : Program) : Prop :=
  (0 < r.body.val.length ∧ r.body.val.length ≤ 16) ∧
  (∀ a ∈ r.body.val, AtomFits r.variables a) ∧
  (∀ c ∈ r.head.val, CellBound r.body.val c) ∧
  (∀ f ∈ r.filters.val, Binds r.body.val f.2)

private theorem cell_correct (c : binding.Cell) (slots : Usize) :
    rule_contract.cell_in_range c slots ⦃ r => r = true ↔ CellFits slots c ⦄ := by
  cases c <;> simp [rule_contract.cell_in_range, CellFits, UScalar.lt_equiv]

theorem body_size_correct (n : Usize) :
    rule_contract.body_size n ⦃ r => r = true ↔ 0 < n.val ∧ n.val ≤ 16 ⦄ := by
  unfold rule_contract.body_size
  split <;> (simp only [Aeneas.Std.WP.spec_ok, decide_eq_true_eq, Bool.false_eq_true]; scalar_tac)

private theorem same_slot_correct (c : binding.Cell) (slot : Usize) :
    rule_contract.same_slot c slot ⦃ r => r = true ↔ c = .Var slot ⦄ := by
  cases c <;> simp [rule_contract.same_slot]

private theorem zero : (0#usize).val = 0 := by decide
private theorem one : (1#usize).val = 1 := by decide

private theorem variable_name_loop_correct (bytes : Slice U8) (i : Usize) :
    rule_contract.variable_name_loop bytes i ⦃ r =>
      r = true ↔ ∀ x ∈ bytes.val.drop i.val, NameByte x ⦄ := by
  rw [rule_contract.variable_name_loop.eq_def]
  try dsimp only
  split
  · rename_i more
    have fits : i.val < bytes.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec bytes i fits)
    intro x atIndex
    rw [← atIndex]
    apply Aeneas.Std.WP.spec_bind (name_byte_correct x)
    intro valid hb
    cases valid with
    | false =>
      change (Result.ok false) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨fun no => (Bool.false_ne_true no).elim, fun all => hb.mpr (all x List.mem_cons_self)⟩
    | true =>
      change (do
        let next ← i + 1#usize
        rule_contract.variable_name_loop bytes next) ⦃ _ ⦄
      step as ⟨next, eq⟩
      apply Aeneas.Std.WP.spec_mono (variable_name_loop_correct bytes next)
      intro r result
      rw [eq] at result
      constructor
      · intro yes y belongs
        rcases List.mem_cons.mp belongs with rfl | tail
        · exact hb.mp rfl
        · exact result.mp yes _ tail
      · intro all
        exact result.mpr (fun y hy => all y (List.mem_cons_of_mem _ hy))
  · rename_i done
    have past : bytes.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by bytes.val.length - i.val
decreasing_by scalar_decr_tac

theorem variable_name_correct (bytes : Slice U8) :
    rule_contract.variable_name bytes ⦃ r => r = true ↔ Name bytes.val ⦄ := by
  unfold rule_contract.variable_name
  dsimp only
  split
  · rename_i tooShort
    have short : bytes.val.length < 2 := by scalar_tac
    simp [Name, Nat.not_le_of_lt short]
  · rename_i enough
    have len : 2 ≤ bytes.val.length := by scalar_tac
    have fits : (0#usize).val < bytes.val.length := by scalar_tac
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec bytes 0#usize fits)
    intro byte found
    have read : bytes.val[0]? = some byte := by
      have eq : bytes.val[(0#usize).val]? = some byte := by
        rw [List.getElem?_eq_getElem fits, ← found]
      simpa only [zero] using eq
    simp only [Name, len, read, Option.some.injEq, true_and, bne_iff_ne]
    by_cases mark : byte = 63#u8
    · simpa [mark, one] using variable_name_loop_correct bytes 1#usize
    · simp [mark]

private theorem atom_in_range_loop_correct (atom : Atom) (slots : Usize) (i : Usize) :
    rule_contract.atom_in_range_loop atom slots i ⦃ r =>
      r = true ↔ ∀ x ∈ atom.val.drop i.val, CellFits slots x ⦄ := by
  rw [rule_contract.atom_in_range_loop.eq_def]
  try dsimp only
  split
  · rename_i more
    have fits : i.val < atom.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.index_usize_spec atom i (by simpa using fits))
    intro x atIndex
    rw [← atIndex]
    apply Aeneas.Std.WP.spec_bind (cell_correct x slots)
    intro valid hx
    cases valid with
    | false =>
      change (Result.ok false) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨fun no => (Bool.false_ne_true no).elim, fun all => hx.mpr (all x List.mem_cons_self)⟩
    | true =>
      change (do
        let next ← i + 1#usize
        rule_contract.atom_in_range_loop atom slots next) ⦃ _ ⦄
      step as ⟨next, eq⟩
      apply Aeneas.Std.WP.spec_mono (atom_in_range_loop_correct atom slots next)
      intro r result
      rw [eq] at result
      constructor
      · intro yes y belongs
        rcases List.mem_cons.mp belongs with rfl | tail
        · exact hx.mp rfl
        · exact result.mp yes _ tail
      · intro all
        exact result.mpr (fun y hy => all y (List.mem_cons_of_mem _ hy))
  · rename_i done
    have past : atom.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by atom.val.length - i.val
decreasing_by scalar_decr_tac

private theorem atom_in_range_correct (atom : Atom) (slots : Usize) :
    rule_contract.atom_in_range atom slots ⦃ r => r = true ↔ AtomFits slots atom ⦄ := by
  simpa only [rule_contract.atom_in_range, zero, List.drop_zero, AtomFits] using
    atom_in_range_loop_correct atom slots 0#usize

private theorem body_in_range_loop_correct (body : Slice Atom) (slots : Usize) (i : Usize) :
    rule_contract.body_in_range_loop body slots i ⦃ r =>
      r = true ↔ ∀ x ∈ body.val.drop i.val, AtomFits slots x ⦄ := by
  rw [rule_contract.body_in_range_loop.eq_def]
  try dsimp only
  split
  · rename_i more
    have fits : i.val < body.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec body i fits)
    intro x atIndex
    rw [← atIndex]
    apply Aeneas.Std.WP.spec_bind (atom_in_range_correct x slots)
    intro valid hx
    cases valid with
    | false =>
      change (Result.ok false) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨fun no => (Bool.false_ne_true no).elim, fun all => hx.mpr (all x List.mem_cons_self)⟩
    | true =>
      change (do
        let next ← i + 1#usize
        rule_contract.body_in_range_loop body slots next) ⦃ _ ⦄
      step as ⟨next, eq⟩
      apply Aeneas.Std.WP.spec_mono (body_in_range_loop_correct body slots next)
      intro r result
      rw [eq] at result
      constructor
      · intro yes y belongs
        rcases List.mem_cons.mp belongs with rfl | tail
        · exact hx.mp rfl
        · exact result.mp yes _ tail
      · intro all
        exact result.mpr (fun y hy => all y (List.mem_cons_of_mem _ hy))
  · rename_i done
    have past : body.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by body.val.length - i.val
decreasing_by scalar_decr_tac

private theorem binds_atom_loop_correct (atom : Atom) (slot : Usize) (i : Usize) :
    rule_contract.binds_atom_loop atom slot i ⦃ r =>
      r = true ↔ ∃ x ∈ atom.val.drop i.val, x = .Var slot ⦄ := by
  rw [rule_contract.binds_atom_loop.eq_def]
  try dsimp only
  split
  · rename_i more
    have fits : i.val < atom.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.index_usize_spec atom i (by simpa using fits))
    intro x atIndex
    rw [← atIndex]
    apply Aeneas.Std.WP.spec_bind (same_slot_correct x slot)
    intro valid hx
    cases valid with
    | true =>
      change (Result.ok true) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨fun _ => ⟨x, List.mem_cons_self, hx.mp rfl⟩, fun _ => rfl⟩
    | false =>
      have no : ¬ (x = .Var slot) := fun yes => Bool.false_ne_true (hx.mpr yes)
      change (do
        let next ← i + 1#usize
        rule_contract.binds_atom_loop atom slot next) ⦃ _ ⦄
      step as ⟨next, eq⟩
      apply Aeneas.Std.WP.spec_mono (binds_atom_loop_correct atom slot next)
      intro r result
      rw [eq] at result
      simp only [List.mem_cons, and_or_left, exists_or, exists_eq_left'] at *
      by_cases same : x = .Var slot
      · exact (no same).elim
      · cases r <;> simp_all [eq_comm]
  · rename_i done
    have past : atom.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by atom.val.length - i.val
decreasing_by scalar_decr_tac

private theorem binds_atom_correct (atom : Atom) (slot : Usize) :
    rule_contract.binds_atom atom slot ⦃ r => r = true ↔ binding.Cell.Var slot ∈ atom.val ⦄ := by
  simpa [rule_contract.binds_atom, zero, eq_comm] using binds_atom_loop_correct atom slot 0#usize

private theorem binds_loop_correct (body : Slice Atom) (slot : Usize) (i : Usize) :
    rule_contract.binds_loop body slot i ⦃ r =>
      r = true ↔ ∃ x ∈ body.val.drop i.val, binding.Cell.Var slot ∈ x.val ⦄ := by
  rw [rule_contract.binds_loop.eq_def]
  try dsimp only
  split
  · rename_i more
    have fits : i.val < body.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec body i fits)
    intro x atIndex
    rw [← atIndex]
    apply Aeneas.Std.WP.spec_bind (binds_atom_correct x slot)
    intro valid hx
    cases valid with
    | true =>
      change (Result.ok true) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨fun _ => ⟨x, List.mem_cons_self, hx.mp rfl⟩, fun _ => rfl⟩
    | false =>
      have no : ¬ (binding.Cell.Var slot ∈ x.val) := fun yes => Bool.false_ne_true (hx.mpr yes)
      change (do
        let next ← i + 1#usize
        rule_contract.binds_loop body slot next) ⦃ _ ⦄
      step as ⟨next, eq⟩
      apply Aeneas.Std.WP.spec_mono (binds_loop_correct body slot next)
      intro r result
      rw [eq] at result
      constructor
      · intro yes
        obtain ⟨y, hy, yp⟩ := result.mp yes
        exact ⟨y, List.mem_cons_of_mem _ hy, yp⟩
      · rintro ⟨y, hy, yp⟩
        rcases List.mem_cons.mp hy with rfl | tail
        · exact (no yp).elim
        · exact result.mpr ⟨y, tail, yp⟩
  · rename_i done
    have past : body.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by body.val.length - i.val
decreasing_by scalar_decr_tac

private theorem binds_correct (body : Slice Atom) (slot : Usize) :
    rule_contract.binds body slot ⦃ r => r = true ↔ Binds body.val slot ⦄ := by
  simpa only [rule_contract.binds, zero, List.drop_zero, Binds] using
    binds_loop_correct body slot 0#usize

private theorem cell_bound_correct (c : binding.Cell) (body : Slice Atom) :
    rule_contract.cell_is_bound c body ⦃ r => r = true ↔ CellBound body.val c ⦄ := by
  cases c with
  | Fixed => simp [rule_contract.cell_is_bound, CellBound]
  | Var i => exact binds_correct body i

private theorem head_is_bound_loop_correct (head : Atom) (body : Slice Atom) (i : Usize) :
    rule_contract.head_is_bound_loop head body i ⦃ r =>
      r = true ↔ ∀ x ∈ head.val.drop i.val, CellBound body.val x ⦄ := by
  rw [rule_contract.head_is_bound_loop.eq_def]
  try dsimp only
  split
  · rename_i more
    have fits : i.val < head.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.index_usize_spec head i (by simpa using fits))
    intro x atIndex
    rw [← atIndex]
    apply Aeneas.Std.WP.spec_bind (cell_bound_correct x body)
    intro valid hx
    cases valid with
    | false =>
      change (Result.ok false) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨fun no => (Bool.false_ne_true no).elim, fun all => hx.mpr (all x List.mem_cons_self)⟩
    | true =>
      change (do
        let next ← i + 1#usize
        rule_contract.head_is_bound_loop head body next) ⦃ _ ⦄
      step as ⟨next, eq⟩
      apply Aeneas.Std.WP.spec_mono (head_is_bound_loop_correct head body next)
      intro r result
      rw [eq] at result
      constructor
      · intro yes y belongs
        rcases List.mem_cons.mp belongs with rfl | tail
        · exact hx.mp rfl
        · exact result.mp yes _ tail
      · intro all
        exact result.mpr (fun y hy => all y (List.mem_cons_of_mem _ hy))
  · rename_i done
    have past : head.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by head.val.length - i.val
decreasing_by scalar_decr_tac

private theorem filters_are_bound_loop_correct (checks : Slice MaterializationFilters.Entry) (body : Slice Atom) (i : Usize) :
    rule_contract.filters_are_bound_loop checks body i ⦃ r =>
      r = true ↔ ∀ x ∈ checks.val.drop i.val, Binds body.val x.2 ⦄ := by
  rw [rule_contract.filters_are_bound_loop.eq_def]
  try dsimp only
  split
  · rename_i more
    have fits : i.val < checks.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec checks i fits)
    intro x atIndex
    rw [← atIndex]
    rcases x with ⟨check, slot⟩
    apply Aeneas.Std.WP.spec_bind (binds_correct body slot)
    intro valid hx
    cases valid with
    | false =>
      change (Result.ok false) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨fun no => (Bool.false_ne_true no).elim, fun all => hx.mpr (all (check, slot) List.mem_cons_self)⟩
    | true =>
      change (do
        let next ← i + 1#usize
        rule_contract.filters_are_bound_loop checks body next) ⦃ _ ⦄
      step as ⟨next, eq⟩
      apply Aeneas.Std.WP.spec_mono (filters_are_bound_loop_correct checks body next)
      intro r result
      rw [eq] at result
      constructor
      · intro yes y belongs
        rcases List.mem_cons.mp belongs with rfl | tail
        · exact hx.mp rfl
        · exact result.mp yes _ tail
      · intro all
        exact result.mpr (fun y hy => all y (List.mem_cons_of_mem _ hy))
  · rename_i done
    have past : checks.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by checks.val.length - i.val
decreasing_by scalar_decr_tac

theorem well_formed_correct (r : Program) :
    rule_contract.well_formed r ⦃ b => b = true ↔ WellFormed r ⦄ := by
  unfold rule_contract.well_formed
  apply Aeneas.Std.WP.spec_bind (body_size_correct (alloc.vec.Vec.len r.body))
  intro positive size
  cases positive
  · change (Result.ok false) ⦃ _ ⦄
    rw [Aeneas.Std.WP.spec_ok]
    refine ⟨fun h => (Bool.false_ne_true h).elim, fun h => ?_⟩
    apply size.mpr
    simpa [alloc.vec.Vec.len] using h.1
  have goodSize : 0 < r.body.val.length ∧ r.body.val.length ≤ 16 := size.mp rfl
  apply Aeneas.Std.WP.spec_bind (body_in_range_loop_correct (alloc.vec.Vec.deref r.body) r.variables 0#usize)
  intro bodyOK bound
  simp only [zero, List.drop_zero, alloc.vec.Vec.deref, Slice.from_val] at bound
  cases bodyOK
  · change (Result.ok false) ⦃ _ ⦄
    simp [WellFormed, goodSize] at bound ⊢
    tauto
  have goodBody := bound.mp rfl
  apply Aeneas.Std.WP.spec_bind (head_is_bound_loop_correct r.head (alloc.vec.Vec.deref r.body) 0#usize)
  intro headOK head
  simp only [zero, List.drop_zero, alloc.vec.Vec.deref, Slice.from_val] at head
  cases headOK
  · change (Result.ok false) ⦃ _ ⦄
    simp [WellFormed, goodSize, goodBody] at head ⊢
    tauto
  have goodHead := head.mp rfl
  apply Aeneas.Std.WP.spec_mono (filters_are_bound_loop_correct
    (alloc.vec.Vec.deref r.filters) (alloc.vec.Vec.deref r.body) 0#usize)
  intro b fs
  simp only [zero, List.drop_zero, alloc.vec.Vec.deref, Slice.from_val] at fs
  change b = true ↔ ∀ f ∈ r.filters.val, Binds r.body.val f.2 at fs
  exact ⟨fun ok => ⟨goodSize, goodBody, goodHead, fs.mp ok⟩, fun well => fs.mpr well.2.2.2⟩

private theorem accepts_loop_correct (program : Slice Program) (i : Usize) :
    rule_contract.accepts_loop program i ⦃ r =>
      r = true ↔ ∀ x ∈ program.val.drop i.val, WellFormed x ⦄ := by
  rw [rule_contract.accepts_loop.eq_def]
  try dsimp only
  split
  · rename_i more
    have fits : i.val < program.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec program i fits)
    intro x atIndex
    rw [← atIndex]
    apply Aeneas.Std.WP.spec_bind (well_formed_correct x)
    intro valid hx
    cases valid with
    | false =>
      change (Result.ok false) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨fun no => (Bool.false_ne_true no).elim, fun all => hx.mpr (all x List.mem_cons_self)⟩
    | true =>
      change (do
        let next ← i + 1#usize
        rule_contract.accepts_loop program next) ⦃ _ ⦄
      step as ⟨next, eq⟩
      apply Aeneas.Std.WP.spec_mono (accepts_loop_correct program next)
      intro r result
      rw [eq] at result
      constructor
      · intro yes y belongs
        rcases List.mem_cons.mp belongs with rfl | tail
        · exact hx.mp rfl
        · exact result.mp yes _ tail
      · intro all
        exact result.mpr (fun y hy => all y (List.mem_cons_of_mem _ hy))
  · rename_i done
    have past : program.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by program.val.length - i.val
decreasing_by scalar_decr_tac

theorem accepts_correct (program : Slice Program) :
    rule_contract.accepts program ⦃ b => b = true ↔ ∀ r ∈ program.val, WellFormed r ⦄ := by
  simpa only [rule_contract.accepts, zero, List.drop_zero] using accepts_loop_correct program 0#usize

theorem gives_evaluation_preconditions {r : Program} (h : WellFormed r) : ValidRule r := by
  have length : (initialSlots r).val.length = r.variables.val := by
    simp [initialSlots]
  have slot (s : Usize) (bound : Binds r.body.val s) : s.val < r.variables.val := by
    obtain ⟨a, belongs, mentions⟩ := bound
    exact h.2.1 a belongs _ mentions
  refine ⟨List.ne_nil_of_length_pos h.1.1, ⟨?_, ?_, ?_⟩⟩
  · intro c found
    have known := h.2.2.1 c found
    cases c with
    | Fixed => trivial
    | Var s =>
      simpa [RuleBinding.Source.bound, length] using slot s known
  · intro a present c found
    have fits := h.2.1 a present c found
    cases c with
    | Fixed => trivial
    | Var => simpa [RuleBinding.Source.bound, CellFits, length] using fits
  · intro f present
    simpa [length] using slot f.2 (h.2.2.2 f present)

/-- Only structurally valid programs can reach the production solver. This
supplies its slot-validity premise from the executable admission check. -/
theorem checked_correct {I F S P : Type} {api : frontier.FactSet F I}
    {members : F → RuleBinding.Source.Quad → Prop} {pending : I → List RuleBinding.Source.Quad}
    {m : relation.BucketStore S U32} {n : relation.BucketStore P RuleRelation.Pair}
    {one : S → U32 → List Nat} {two : P → RuleRelation.Pair → List Nat}
    (facts : RuleFrontier.FactsContract api members pending)
    (single : RuleRelation.StoreContract m one) (pair : RuleRelation.StoreContract n two)
    (program : Slice Program) (kinds : Slice U8) (initial : Slice RuleBinding.Source.Quad)
    (domain : List RuleBinding.Source.Quad) (capacity : domain.length ≤ Usize.max)
    (seedInside : initial.val ⊆ domain)
    (heads : ∀ q, RuleRound.Ready program.val kinds domain q → q ∈ domain) :
    saturation.checked api m n program kinds initial ⦃ r =>
      match r with
      | none => ¬ ∀ p ∈ program.val, WellFormed p
      | some result => (∀ p ∈ program.val, WellFormed p) ∧
        RuleSaturation.Completion program.val kinds initial.val domain result.1.status result.1.inferred.val ⦄ := by
  unfold saturation.checked
  apply Aeneas.Std.WP.spec_bind (accepts_correct program)
  intro accepted check
  cases accepted with
  | false =>
    simp only [Bool.false_eq_true, ite_false, Aeneas.Std.WP.spec_ok]
    exact fun well => Bool.false_ne_true (check.mpr well)
  | true =>
    have well := check.mp rfl
    have valid : ∀ p ∈ program.val, ValidRule p :=
      fun p belongs => gives_evaluation_preconditions (well p belongs)
    apply Aeneas.Std.WP.spec_bind (RuleSaturation.run_correct facts single pair program kinds valid
      initial domain capacity seedInside heads)
    intro result proved
    rw [Aeneas.Std.WP.spec_ok]
    exact ⟨well, proved⟩

/-- info: 'RuleContract.variable_name_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms variable_name_correct

/-- info: 'RuleContract.checked_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms checked_correct

end RuleContract
