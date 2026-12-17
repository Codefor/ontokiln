import src.shacl.constraints

open Constraints

theorem exclusive_or : ¬satisfied .exactlyOne 2 0 ∧ satisfied .exactlyOne 2 1 ∧
    ¬satisfied .exactlyOne 2 2 ∧ violation .ask (some false) 0 = some true ∧
    violation .select none 0 = some false := by simp [satisfied, violation]

-- Check distinct payloads, repeated rows and a failure after a valid row.
theorem solution_payloads :
    solutions (fun _ => false) Nat.succ () [2, 1, 2] = .ok [3, 2, 3] := by rfl

theorem solution_failure :
    solutions (· == 2) Nat.succ () [1, 2] = .error () := by rfl
