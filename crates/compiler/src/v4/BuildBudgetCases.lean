import crates.compiler.src.v4.BuildBudget

open BuildBudget

theorem stopped_pack : canPack true false = false ∧ canPack true true = true := by decide
theorem stopped_delivery : canDeliver true false = false ∧ canDeliver true true = true := by decide
