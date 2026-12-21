import DecisionRust
import src.diff
import src.engine.ContractDecisions

namespace CoreV4.AP16

theorem multiplicity (before after : Nat) :
    let delta := Captured.balance before after
    (if Captured.removed delta then delta.natAbs else 0) = ContractDecisions.removalCount before after ∧
    (if Captured.removed delta then 0 else delta.natAbs) = after - before := by
  simp [Captured.balance, Captured.removed, ContractDecisions.removalCount]
  split <;> omega

theorem samples (count limit shown : Nat) (bounded : shown ≤ limit) :
    shown + Captured.sample count limit shown = min (shown + count) limit := by
  unfold Captured.sample
  omega

theorem complete_only (a b complete : Nat) :
    (Captured.complete a complete && Captured.complete b complete) = true ↔
      a = complete ∧ b = complete := by
  simp [Captured.complete]

/-- Production counts by key. The product model independently erases
one matching occurrence at a time and does not know signed counters. -/
theorem per_key {α : Type} [DecidableEq α] (a b : List α) (x : α) :
    let delta := Captured.balance (a.count x) (b.count x)
    (if Captured.removed delta then delta.natAbs else 0) = (ProductDiff.excess a b).count x ∧
    (if Captured.removed delta then 0 else delta.natAbs) = (ProductDiff.excess b a).count x := by
  simp only [ProductDiff.excess_count]
  exact multiplicity _ _

theorem counter16 : Captured.balance 2 1 = -1 := by decide

end CoreV4.AP16
