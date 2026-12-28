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

end RuntimeBudget
