import DecisionRust
import crates.compiler.src.v4.BuildBudget

/-! K32. The source projection fixes the candidate and pivot steps, the
shared terminal evaluation and binding rollback, and the frontier/delivery
gates. The same bucket, binding and rule head operations are used by the
ordinarily extracted materializer. The window counts admitted visits.
One index lookup and cleanup are outside this count. K37 covers
the subsequent frontier transition. -/
namespace SaturationControl

theorem counterscanwindow :
    Captured.visitStep 0 true = some 255 ∧ Captured.visitStep 0 false = none := by decide

theorem visit_step (remaining : Nat) (live : Bool) :
    Captured.visitStep remaining live = slotsAfter remaining live := by rfl

theorem window_count (remaining next : Nat) (h : remaining ≤ 256)
    (step : Captured.visitStep remaining true = some next) : next < 256 := by
  cases remaining <;> simp_all [Captured.visitStep, Captured.saturationWindow] <;> omega

theorem replay_live (visits : List α) (remaining : Nat) :
    replay Captured.visitStep visits remaining = some visits := by
  induction visits generalizing remaining with
  | nil => rfl
  | cons head tail ih =>
    cases remaining <;> simp [replay, Captured.visitStep, ih]

theorem advance_gate (roundDone live : Bool) :
    Captured.advanceRuleFrontier roundDone live = mayAdvance roundDone live := by rfl

end SaturationControl
