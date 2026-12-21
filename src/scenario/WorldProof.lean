import DecisionRust
import src.engine.Analysis
import src.engine.ContractDecisions

namespace CoreV4.AP13

theorem budget (previous choices cap : Nat) (nonempty : 0 < choices) :
    Captured.worldBudget previous choices cap = ContractDecisions.worldBudget previous choices cap := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.worldBudget, ContractDecisions.worldBudget, Nat.le_div_iff_mul_le nonempty,
    Nat.le_min]

theorem missing_world (seen worlds count : Nat) (missing : seen < worlds) :
    (if Captured.everyWorld seen worlds then count else 0) = 0 := by
  simp [Captured.everyWorld, Nat.ne_of_lt missing]

theorem cumulative (left a b : Nat) :
    (Captured.charge left a).bind (fun r => Captured.charge r b) =
      Captured.charge left (a + b) := by
  unfold Captured.charge
  by_cases ha : a ≤ left
  · by_cases hb : b ≤ left - a
    · simp [ha, hb, show a + b ≤ left by omega, Nat.sub_sub]
    · simp [ha, hb, show ¬ a + b ≤ left by omega]
  · simp [ha, show ¬ a + b ≤ left by omega]

def spend (left : Nat) : List Nat → Option Nat
  | [] => some left
  | n :: rest => (Captured.charge left n).bind fun remaining => spend remaining rest

/-- Apply independently to each of the six additive report fields, across
all worlds including those with no returned solutions. -/
theorem all_worlds (charges : List Nat) (cap : Nat) :
    (spend cap charges).isSome = ProductAnalysis.fund charges cap ∧
    ((spend cap charges).isSome = true ↔ charges.sum ≤ cap) := by
  suffices h : (spend cap charges).isSome = ProductAnalysis.fund charges cap by
    exact ⟨h, by rw [h, ProductAnalysis.fund_iff]⟩
  induction charges generalizing cap with
  | nil => rfl
  | cons n rest ih =>
    by_cases ok : n ≤ cap <;> simp [spend, Captured.charge, ProductAnalysis.fund, ok, ih]

theorem counter13 : Captured.everyWorld 1 2 = false := by decide

end CoreV4.AP13
