import crates.pack.src.v4.Iteration

namespace Iteration.Cases

/-- State 2 is exhausted. State 3 is a failure, with no successful pull. -/
private def read (i : Nat) (row : Option Nat) (j : Nat) : Prop :=
  (i = 0 ∧ row = some 7 ∧ j = 1) ∨ (i = 1 ∧ row = some 9 ∧ j = 2) ∨
  (i = 2 ∧ row = none ∧ j = 2)

theorem complete :
    Emits read 0 [7,9] ∧ ¬ Emits read 0 [7] ∧ ¬ Emits read 0 [7,7] ∧
    ¬ Emits read 0 [9,7] ∧ ¬ Emits read 3 [] := by
  simp [Emits, read]

theorem paused :
    Pause read 0 [] 0 ∧ ¬ Pause read 0 [] 1 ∧ Pause read 0 [7] 1 ∧
    ¬ Pause read 0 [7] 2 ∧ ¬ Pause read 0 [9] 1 ∧ Emits read 1 [9] := by
  simp [Pause, Emits, read]

end Iteration.Cases
