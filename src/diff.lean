import Std

/-! The caller observes a count in each direction, potentially only a sample,
and separately whether sequence order changed. The same multiset contract
applies to SELECT rows, physical quads per view, documents, rules and violations.
Keys must already include the externally visible fields, never Pack-local IDs. -/
namespace ProductDiff

structure Direction (α : Type) where
  count : Nat
  samples : List α
  deriving DecidableEq

structure Delta (α : Type) where
  removed : Direction α
  added : Direction α
  reordered : Bool
  deriving DecidableEq

variable {α : Type} [DecidableEq α]

/-- Specify totals by an existential full multiset, not the samples.
A producer may choose a different valid sample order. -/
def Exact (xs ys : List α) (limit : Nat) (d : Direction α) : Prop :=
  (∃ all : List α, all.length = d.count ∧
    ∀ x, all.count x = xs.count x - ys.count x) ∧
  d.samples.length = min limit d.count ∧
  ∀ x, d.samples.count x ≤ xs.count x - ys.count x

def Correct (xs ys : List α) (limit : Nat) (d : Delta α) : Prop :=
  Exact xs ys limit d.removed ∧ Exact ys xs limit d.added ∧ (d.reordered = true ↔ xs ≠ ys)

-- Pair each occurrence with at most one occurrence on the other side.
def excess (xs : List α) : List α → List α
  | [] => xs
  | y :: ys => excess (xs.erase y) ys

theorem excess_count (xs ys : List α) (x : α) :
    (excess xs ys).count x = xs.count x - ys.count x := by
  induction ys generalizing xs with
  | nil => simp [excess]
  | cons y ys ih =>
    rw [excess, ih, List.count_erase, List.count_cons]
    split <;> omega

def checkDirection (xs ys : List α) (limit : Nat) (d : Direction α) : Bool :=
  d.count == (excess xs ys).length && d.samples.length == min limit d.count &&
    d.samples.all fun x => decide (d.samples.count x ≤ xs.count x - ys.count x)

theorem direction_iff (xs ys : List α) (limit : Nat) (d : Direction α) :
    checkDirection xs ys limit d = true ↔ Exact xs ys limit d := by
  simp only [checkDirection, Bool.and_eq_true, beq_iff_eq, and_assoc, List.all_eq_true,
    decide_eq_true_eq, Exact]
  constructor
  · rintro ⟨total, size, freq⟩
    refine ⟨⟨excess xs ys, total.symm, excess_count _ _⟩, size, fun x => ?_⟩
    by_cases h : x ∈ d.samples
    · exact freq _ h
    · rw [List.count_eq_zero_of_not_mem h]; exact Nat.zero_le _
  · rintro ⟨⟨all, total, freq⟩, size, sample⟩
    have perm : all.Perm (excess xs ys) := List.perm_iff_count.mpr fun x =>
      (freq x).trans (excess_count xs ys x).symm
    exact ⟨total.symm.trans perm.length_eq, size, fun x _ => sample x⟩

def check (xs ys : List α) (limit : Nat) (d : Delta α) : Bool :=
  checkDirection xs ys limit d.removed && checkDirection ys xs limit d.added &&
    d.reordered == (xs != ys)

theorem check_iff (xs ys : List α) (limit : Nat) (d : Delta α) :
    check xs ys limit d = true ↔ Correct xs ys limit d := by
  simp only [check, Bool.and_eq_true, and_assoc, direction_iff, Correct, beq_iff_eq]
  rw [Bool.eq_iff_iff (a := d.reordered) (b := xs != ys)]
  simp

theorem zero_iff {xs ys : List α} {limit : Nat} {d : Direction α} (ok : Exact xs ys limit d) :
    d.count = 0 ↔ ∀ x, xs.count x ≤ ys.count x := by
  obtain ⟨⟨all, size, counts⟩, _⟩ := ok
  rw [← size, List.length_eq_zero_iff]
  constructor
  · intro empty x
    have h := counts x
    rw [empty, List.count_nil] at h
    omega
  · intro h
    apply List.Perm.eq_nil
    apply List.perm_iff_count.mpr
    intro x
    rw [counts, List.count_nil]
    exact Nat.sub_eq_zero_of_le (h x)

/-- Holds even for a sample budget of zero. Loss of a duplicate differs
from a pure reordering; neither can hide behind a short sample. -/
theorem unchanged_iff {xs ys : List α} {limit : Nat} {d : Delta α}
    (ok : Correct xs ys limit d) :
    (d.removed.count = 0 ∧ d.added.count = 0) ↔ xs.Perm ys := by
  rw [zero_iff ok.1, zero_iff ok.2.1, List.perm_iff_count]
  exact ⟨fun h x => Nat.le_antisymm (h.1 x) (h.2 x),
    fun h => ⟨fun x => Nat.le_of_eq (h x), fun x => Nat.le_of_eq (h x).symm⟩⟩

/-- Only a completed read can supply the rows for a comparison. -/
def accept (a b : Option (List α)) (limit : Nat) (d : Delta α) : Bool :=
  match a, b with
  | some xs, some ys => check xs ys limit d
  | _, _ => false

theorem complete_iff (a b : Option (List α)) (limit : Nat) (d : Delta α) :
    accept a b limit d = true ↔
    ∃ xs ys, a = some xs ∧ b = some ys ∧ Correct xs ys limit d := by
  cases a <;> cases b <;> simp [accept, check_iff]

end ProductDiff
