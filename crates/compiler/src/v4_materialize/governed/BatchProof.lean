import DecisionRust
import src.engine.Cost

/-! K22. Arithmetic of sampled indexed lookups. The hit count is an
estimate. Exactness is conditional on the supplied physical counts. -/
namespace Cost.Batch

theorem counterbatch : Captured.batchRead 8 7 2 = 114 := by decide

theorem price (depth lookups visits : Nat) :
    Captured.batchRead depth lookups visits = batchRead depth lookups visits := by
  unfold Captured.batchRead batchRead
  rw [Nat.mul_comm lookups]

theorem exact (depth : Nat) (widths : List Nat) :
    Captured.batchRead depth widths.length widths.sum =
      (widths.map (fun w => 2 * depth + w)).sum := by
  rw [price]
  induction widths with
  | nil => simp [batchRead]
  | cons w ws ih =>
    simp only [List.length_cons, List.sum_cons, List.map_cons, ← ih]
    unfold batchRead
    rw [Nat.mul_succ]
    omega

theorem empty (depth lookups : Nat) :
    Captured.batchRead depth lookups 0 = 2 * depth * lookups := by
  rw [price]; simp [batchRead]

theorem saving (depth lookups visits prior : Nat) (le : visits ≤ lookups * prior) :
    Captured.batchRead depth lookups visits + (lookups * prior - visits) =
      lookups * Captured.accessCost depth prior := by
  unfold Captured.batchRead Captured.accessCost
  rw [Nat.mul_add]; omega

theorem widened (depth lookups visits : Nat) (d : depth ≤ 33)
    (k : lookups < 2^64) (v : visits < 2^64) :
    Captured.batchRead depth lookups visits < 2^128 := by
  have := Nat.mul_le_mul_left lookups (show 2 * depth ≤ 66 by omega)
  unfold Captured.batchRead
  omega

theorem within_budget (depth lookups visits cap : Nat) :
    Captured.room 0 (Captured.batchRead depth lookups visits) cap ↔
      batchRead depth lookups visits ≤ cap := by
  rw [price]; simp [Captured.room]

end Cost.Batch
