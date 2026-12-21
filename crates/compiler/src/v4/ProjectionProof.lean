import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP03

theorem selection (obj typ : Bool) :
    Captured.selected obj typ = ContractDecisions.selected obj typ := by
  cases obj <;> cases typ <;> decide

theorem budgets (m d r cap : Nat) :
    (Captured.projectLimit0 m d r cap && Captured.projectLimit1 m d r cap &&
     Captured.projectLimit2 m d r cap && Captured.projectLimit3 m d r cap &&
     Captured.projectLimit4 m d r cap && Captured.projectLimit5 m d r cap) = true ↔
      m ≤ cap ∧ d ≤ cap ∧ r ≤ cap := by
  simp [Captured.projectLimit0, Captured.projectLimit1, Captured.projectLimit2,
    Captured.projectLimit3, Captured.projectLimit4, Captured.projectLimit5]
  grind

theorem counter03 : Captured.selected true false = false := by decide

end CoreV4.AP03
