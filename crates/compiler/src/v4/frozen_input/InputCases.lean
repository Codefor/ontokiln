import crates.compiler.src.v4.frozen_input.Spec

open FrozenInput

theorem base_policy : externalBase .turtle ∧ externalBase .trig ∧
    ¬externalBase .ntriples ∧ ¬externalBase .nquads := by
  simp [externalBase]

section
open FrozenInput.Preparation
theorem prepare_abort : publish true true = true ∧ publish true false = false := by decide
end
