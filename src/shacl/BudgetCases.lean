import src.shacl.budget

open ShaclBudget

theorem last_visit : Allows 2 2 1 2 ∧ ¬Allows 2 2 2 2 ∧ ¬Allows 3 2 0 2 ∧
    ¬Allows 0 0 0 0 := by simp [Allows]
