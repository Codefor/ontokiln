import src.engine.publication

open Publication

theorem publish_complete :
    expected id id 7 (.ok true) = .ok true ∧ expected id id 7 (.ok false) = .error 7 ∧
    expected id id 7 (.error 4) = .error 4 := by exact ⟨rfl,rfl,rfl⟩
