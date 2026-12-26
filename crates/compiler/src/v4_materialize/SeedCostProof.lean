import DecisionRust
import src.engine.Cost

/-! K5. Predicate filtering before saturation. A variable predicate borrows
the whole input, no program borrows an empty slice. For a nonempty fixed
predicate set AP01 projects the branch after the first full filter count.
The relevant unit is a quad tested against the predicate bitmap. -/
namespace Cost.Seed

theorem counterseedcopy : Captured.dense 3 5 = true := by decide

def copied (n hits : Nat) := if Captured.dense hits n then 0 else hits

theorem selected (n hits : Nat) : copied n hits = seedRows n hits := by
  unfold copied Captured.dense seedRows
  simp only [decide_eq_true_eq]
  grind

theorem copy_bound (n hits : Nat) : 16 * copied n hits ≤ 8 * n := by
  rw [selected]
  unfold seedRows
  split <;> omega

/-- A second scan fills the selected vector only for the sparse case. -/
theorem seed_work (n hits : Nat) :
    let visits := n + (if Captured.dense hits n then 0 else n)
    visits ≤ 2*n ∧ (visits = n ↔ n = 0 ∨ n < 2*hits) := by
  simp only [Captured.dense, decide_eq_true_eq]
  grind

end Cost.Seed
