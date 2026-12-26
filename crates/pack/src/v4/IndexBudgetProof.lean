import DecisionRust
import crates.pack.src.v4.IndexCostProof

/-! K34. The const checked branch checks before admitting each dense
window. The three walks carry their original state through window boundaries.
The sparse branch checks between the two library sorts. The size of a
single sort, allocation, and observation of the clock are external. -/
namespace IndexBudget

theorem counterindexwidth :
    Captured.indexWindowEnd 0 8193 = 4096 ∧
    Captured.indexWindowEnd 8192 8193 = 8193 := by decide

theorem window_bound (start rows : Nat) (pending : start < rows) :
    Captured.indexWindowEnd start rows = Cost.indexWindowEnd start rows ∧
    start < Captured.indexWindowEnd start rows ∧
    Captured.indexWindowEnd start rows ≤ rows ∧
    Captured.indexWindowEnd start rows - start ≤ 4096 := by
  change min (start + 4096) rows = min (start + 4096) rows ∧
    start < min (start + 4096) rows ∧
    min (start + 4096) rows ≤ rows ∧ min (start + 4096) rows - start ≤ 4096
  refine ⟨rfl, Nat.lt_min.mpr ⟨by omega, pending⟩, Nat.min_le_right _ _, ?_⟩
  have clipped := Nat.min_le_left (start + 4096) rows
  omega

/-- Saturation near the word limit still yields the mathematical end,
since the row count already fits in the same word. -/
theorem saturating_end (start rows biggest : Nat) (fits : rows ≤ biggest) :
    min (min (start + Captured.indexWidth) biggest) rows =
      Captured.indexWindowEnd start rows := by
  simp only [Captured.indexWindowEnd]
  omega

theorem count_resume {α : Type} (digit : α → Nat) (k initial : Nat)
    (first rest : List α) :
    Cost.Index.walk digit (first ++ rest) k initial =
      Cost.Index.walk digit rest k (Cost.Index.walk digit first k initial) := by
  simp [Cost.Index.walk, List.foldl_append]

/-- A successful first scatter window leaves the same output and
cursor state as the corresponding prefix of an unpartitioned scatter. -/
theorem scatter_resume {α : Type} (digit : α → Nat) (table : Nat → Nat)
    (out first rest : List α) :
    Cost.Index.scatter digit table out (first ++ rest) =
      Cost.Index.scatter digit
        (first.foldl (fun cursors row => Cost.Index.bump cursors (digit row)) table)
        (Cost.Index.scatter digit table out first) rest := by
  induction first generalizing table out with
  | nil => rfl
  | cons x tail ih =>
    simp only [List.cons_append, List.foldl_cons, Cost.Index.scatter, ih]

theorem sparse_gate (posComplete live : Bool) :
    Captured.continueIndex posComplete live = Cost.continueIndex posComplete live := rfl

end IndexBudget
