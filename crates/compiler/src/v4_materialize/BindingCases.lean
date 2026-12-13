import crates.compiler.src.v4_materialize.binding

open RuleBinding

theorem repeated_variable :
    Covers (fun _ : Nat => some 4) (.var 0, 4) ∧
    ¬Covers (fun _ : Nat => some 4) (.var 0, 5) ∧
    ¬Covers (fun _ : Nat => some 4) (.fixed 3, 4) := by
  simp [Covers]
