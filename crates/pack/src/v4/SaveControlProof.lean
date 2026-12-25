import DecisionRust
import src.engine.Cost

/-! K28. The production route supplies the exact size before creating a
temporary file. The pack sink checks before installing, records successful
installation and then attempts directory sync. Request checks, actual OS
operations and elapsed time are inputs to this projection. -/
namespace Cost.SaveControl

theorem countersavebytes :
    Captured.saveTooLarge 52 52 = false ∧ Captured.saveTooLarge 53 52 = true := by decide

theorem cap (bytes limit : Nat) :
    (!Captured.saveTooLarge bytes limit) = outputFits bytes limit := by
  by_cases fits : bytes ≤ limit
  · have below : ¬ bytes > limit := by omega
    simp [Captured.saveTooLarge, outputFits, fits, below]
  · have above : bytes > limit := by omega
    simp [Captured.saveTooLarge, outputFits, fits, above]

theorem prepare_window (left bytes : Nat) (room : left ≤ Captured.ioWindow)
    (input : 0 < bytes) :
    let n := Captured.saveStageWidth Captured.ioWindow left bytes
    0 < n ∧ n ≤ bytes ∧ n ≤ Captured.ioWindow := by
  by_cases drained : left = 0
  · simp [Captured.saveStageWidth, Captured.ioWindow, drained] <;> omega
  · simp [Captured.saveStageWidth, drained]
    omega

theorem publication (ready live installation durable : Bool) :
    Captured.saveReceipt ready live installation durable =
      savePublication ready live installation durable := by
  cases ready <;> cases live <;> cases installation <;> cases durable <;> decide

end Cost.SaveControl
