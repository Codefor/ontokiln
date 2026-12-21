import DecisionRust
import src.engine.Control
import src.engine.ContractDecisions

namespace CoreV4.AP11

theorem boundary (used limit : Nat) :
    Captured.overBudget used limit = ContractDecisions.overBudget used limit ∧
    Captured.overRows used limit = ContractDecisions.overBudget used limit := by
  simp [Captured.overBudget, Captured.overRows, ContractDecisions.overBudget, Nat.lt_succ_iff]

/-- Saturation cannot hide the first violation of a bounded counter. -/
theorem bounded_increment (used limit : Nat) (bounded : limit < 2^64)
    (next : Captured.overBudget used limit = false) :
    used + 1 ≤ limit ∧ used + 1 < 2^64 := by
  simp [Captured.overBudget] at next
  omega

theorem stop_wins {α : Type} (result : Option α) :
    Captured.deliver true result = none ∧ Captured.deliver false result = result := by
  exact ⟨rfl,rfl⟩

theorem usage (limit : Option Nat) (used : Nat) :
    limit.any (Captured.overBudget used) = ProductControl.over limit (used + 1) := by
  cases limit <;> simp [ProductControl.over, Captured.overBudget, Nat.lt_succ_iff]

theorem counter11 : Captured.overBudget 3 3 = true := by decide

end CoreV4.AP11
