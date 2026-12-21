import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP12

theorem all_used (n : Nat) (used : List Nat) :
    Captured.allUsed n used = ContractDecisions.allUsed n used := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.allUsed, ContractDecisions.allUsed]

theorem replay (n cap : Nat) (doc sha d h : String) :
    (Captured.exhausted n cap = false ↔ n ≤ cap) ∧
    (Captured.source doc sha d h = true ↔ doc = d ∧ sha = h) := by
  simp [Captured.exhausted, Captured.source]

/-- An edge from a premise to a later consumer. -/
inductive Supports (uses : Nat → Nat → Prop) (goal : Nat) : Nat → Prop
  | target : Supports uses goal goal
  | via {i j} : uses j i → Supports uses goal j → Supports uses goal i

/-- An unused but valid row is different from an invalid premise. The
backwards reference bound makes checking direct uses enough for reachability. -/
theorem connected (goal : Nat) (used : List Nat) (uses : Nat → Nat → Prop)
    (marks : ∀ i ∈ used, ∃ j, j ≤ goal ∧ i < j ∧ uses j i)
    (checked : Captured.allUsed (goal + 1) used = true) :
    ∀ i ≤ goal, Supports uses goal i := by
  rw [all_used] at checked
  simp [ContractDecisions.allUsed] at checked
  suffices ∀ k i, i ≤ goal → goal - i ≤ k → Supports uses goal i from
    fun i hi => this goal i hi (by omega)
  intro k
  induction k with
  | zero =>
    intro i hi hk
    have : i = goal := by omega
    subst i
    exact .target
  | succ k ih =>
    intro i hi hk
    by_cases eq : i = goal
    · subst i
      exact .target
    obtain ⟨j, hj, strict, usedBy⟩ := marks i (checked i (by omega))
    exact .via usedBy (ih j hj (by omega))

theorem counter12 : Captured.allUsed 2 [] = false := by decide

end CoreV4.AP12
