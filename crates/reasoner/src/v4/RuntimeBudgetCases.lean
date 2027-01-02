import crates.reasoner.src.v4.RuntimeBudget

namespace RuntimeBudget

-- Two live accumulators share an allowance. The second append includes
-- two separator bytes and four literal bytes.
theorem simultaneous_boundary :
    (do
      let live ← reserve 11 2 (appendBytes false 2 3)
      reserve 11 live (appendBytes true 2 4)) = some 11 ∧
    (do
      let live ← reserve 10 2 (appendBytes false 2 3)
      reserve 10 live (appendBytes true 2 4)) = none := by
  decide

-- Preparing four dense slots and visiting two candidates leave no room
-- for a native call. A warm request can start without those charges.
theorem cold_charge_boundary :
    (do
      let charged ← reserve 6 0 4
      let charged ← reserve 6 charged 2
      reserve 6 charged 1) = none ∧ reserve 1 0 1 = some 1 := by
  decide

theorem component_input :
    reserve 8 2 (nativeWork [0, 5]) = some 8 ∧
    reserve 7 2 (nativeWork [0, 5]) = none ∧ nativeWork [] = 1 := by decide

-- The asserted type range includes a duplicate from another named graph.
-- The subclass range then spends the remainder of the same request budget.
theorem class_projection_physical :
    classProjection 10 1 6 3 = .scan 7 4 ∧
    classProjection 7 4 6 2 = .scan 5 6 ∧
    classProjection 7 4 5 2 = .stopped := by decide

-- An overwide range selects the fallback without a reservation or a read.
theorem class_projection_route :
    classProjection 2 1 1 3 = .fallback ∧
    classProjection 2 1 3 2 = .scan 0 3 := by decide

end RuntimeBudget

namespace RuntimeBudget

theorem shared_boundary :
    remainingRun 9 0 [2,3,4] = some 9 ∧ remainingRun 8 0 [2,3,4] = none ∧
    remainingRun 8 5 [0,3] = some 8 ∧ remainingRun 0 0 [] = some 0 := by decide

end RuntimeBudget
