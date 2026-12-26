import DecisionRust
import crates.compiler.src.v4.frozen_input.Spec

/-! K29. The projection checks actual read and hash slices, the document
and parser loops, and the final check before a PreparedSources value.
Parser steps, file I/O, hashing, allocation and the callback are inputs. -/
namespace FrozenInput.Preparation

theorem read_window : Captured.sourceReadBytes = readBytes := by decide

theorem pull_window (accepted : Nat) :
    Captured.sourcePullDue accepted = pullDue accepted := by
  rfl

theorem publication (ready running : Bool) :
    Captured.sourcePrepared ready running = publish ready running := by
  rfl

theorem counterprepare : Captured.sourcePullDue 256 = true ∧
    Captured.sourcePullDue 255 = false := by decide

end FrozenInput.Preparation
