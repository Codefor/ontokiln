import crates.compiler.src.v4.BuildBudget

open BuildBudget

theorem stopped_pack : canPack true false = false ∧ canPack true true = true := by decide
theorem stopped_delivery : canDeliver true false = false ∧ canDeliver true true = true := by decide
theorem reserve_single_source :
    reserveSingleSource 0 = false ∧ reserveSingleSource 1 = true ∧
    reserveSingleSource 2 = false := by decide

theorem stopped_run :
    BuildSort.startsRun 1 false = false ∧ BuildSort.startsRun 1 true = true := by decide

theorem stopped_round :
    SaturationControl.mayAdvance true false = false ∧
      SaturationControl.mayAdvance false true = false := by decide
theorem frontier_visit :
    BuildFrontier.mayVisit 0 false = false ∧ BuildFrontier.mayVisit 4095 false = true ∧
      BuildFrontier.mayVisit 4096 false = false := by decide
theorem frontier_sort : BuildFrontier.sortRows 4097 = 4096 := by decide
theorem frontier_seed :
    BuildFrontier.seedRows 4097 false = 0 ∧ BuildFrontier.seedRows 4097 true = 4096 ∧
      BuildFrontier.seedRows 23 true = 23 := by decide

theorem frontier_reservation :
    BuildFrontier.reserveRows 4096 true = 0 ∧
      BuildFrontier.reserveRows 4097 true = 4097 ∧
      BuildFrontier.reserveRows 4097 false = 0 := by decide

theorem frontier_rebuild_target :
    BuildFrontier.rebuildTarget 8192 4097 12289 16383 = none ∧
      BuildFrontier.rebuildTarget 8192 4097 12288 12289 = some 12289 ∧
      BuildFrontier.rebuildTarget 8192 4097 12288 12288 = none := by decide

theorem frontier_append_fact :
    BuildFrontier.appendFact ([1, 2] : List Nat) 7 = some 7 ∧
      BuildFrontier.appendFact ([] : List Nat) 3 = some 3 := by decide

theorem frontier_suffix :
    BuildFrontier.suffixRows [0, 3, 5, 8] 3 = [3, 5, 8] ∧
      BuildFrontier.suffixRows [0, 3, 5, 8] 9 = [] := by decide
