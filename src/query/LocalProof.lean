import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP06

theorem admission (sel ask data raw expanded : Bool) :
    Captured.localRead sel ask data raw expanded =
      ContractDecisions.localRead sel ask data (raw && expanded) := by
  cases sel <;> cases ask <;> cases data <;> cases raw <;> cases expanded <;> decide

theorem operators (fromWord serviceWord qualified : Bool) :
    Captured.rejectToken fromWord serviceWord qualified = true ↔
      (fromWord = true ∨ serviceWord = true) ∧ qualified = false := by
  simp [Captured.rejectToken, Captured.keyword]

/-- On successful integer recognition no machine-width bound is needed. -/
theorem integer_operations (x y : Int) :
    Captured.add x y = x + y ∧ Captured.subtract x y = x - y ∧
    Captured.multiply x y = x * y := by
  exact ⟨rfl,rfl,rfl⟩

theorem counter06 : Captured.rejectToken false true false = true := by decide

end CoreV4.AP06
