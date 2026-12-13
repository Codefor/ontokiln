import crates.compiler.src.v4.frozen_input.Spec

open FrozenInput

theorem base_policy : externalBase .turtle ∧ externalBase .trig ∧
    ¬externalBase .ntriples ∧ ¬externalBase .nquads := by
  simp [externalBase]
