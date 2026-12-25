import crates.compiler.src.v4.BuildBudget

open BuildBudget

theorem stopped_pack : canPack true false = false ∧ canPack true true = true := by decide
theorem stopped_delivery : canDeliver true false = false ∧ canDeliver true true = true := by decide

theorem stopped_run :
    BuildSort.startsRun 1 false = false ∧ BuildSort.startsRun 1 true = true := by decide

theorem stopped_round :
    SaturationControl.mayAdvance true false = false ∧
      SaturationControl.mayAdvance false true = false := by decide
