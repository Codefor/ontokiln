import src.shacl.constraints

open Constraints

theorem exclusive_or : ¬satisfied .exactlyOne 2 0 ∧ satisfied .exactlyOne 2 1 ∧
    ¬satisfied .exactlyOne 2 2 ∧ violation .ask (some false) 0 = some true ∧
    violation .select none 0 = some false := by simp [satisfied, violation]
