import crates.pack.src.v4.ValidationBudget

open PackValidation

theorem stopped_validation :
    canReturn true false = false ∧ canReturn false true = false := by decide
