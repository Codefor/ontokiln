import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP09

theorem follow (p disjoint : Nat) (v : String) :
    Captured.followSibling p disjoint v =
      ContractDecisions.followSibling (decide (p = disjoint)) (decide (v = "true")) := by
  simp [Captured.followSibling, ContractDecisions.followSibling]

/-- The whole sibling set can be shared by multiple parents. -/
theorem reachable (p disjoint : Nat) (v : String) (seen links : List Nat) (child : Nat) :
    child ∈ (if Captured.followSibling p disjoint v then seen ++ links else seen) ↔
      child ∈ seen ∨ (p = disjoint ∧ v = "true" ∧ child ∈ links) := by
  simp [Captured.followSibling]
  split <;> simp_all <;> grind

theorem counter09 : Captured.followSibling 1 1 "true" = true := by decide

end CoreV4.AP09
