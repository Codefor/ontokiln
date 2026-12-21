import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP01

theorem profiles : Captured.profiles = ContractDecisions.profiles := by decide

theorem user_rules (profile : String) (count : Nat) :
    Captured.directGuard profile count = Captured.preparedGuard profile count ∧
    (Captured.preparedGuard profile count = false ↔ profile = "no-rules-v1" ∧ count ≠ 0) := by
  simp [Captured.directGuard, Captured.preparedGuard]

/-- Includes a head-only predicate, regardless of the density optimization. -/
theorem seed (used facts : List Nat) (predicate : Nat) (required : predicate ∈ used) :
    predicate ∈ Captured.seed used facts ↔ predicate ∈ facts := by
  have h : used.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem required)
  simp only [Captured.seed, h, Bool.false_eq_true, ↓reduceIte]
  split <;> simp [required]

theorem counter01 : "datalog-v1" ∈ Captured.profiles := by decide

end CoreV4.AP01
