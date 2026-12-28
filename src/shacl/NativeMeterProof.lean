import DecisionRust
import crates.reasoner.src.v4.RuntimeBudget

namespace RuntimeBudget.Native

private theorem fold_sum (sizes : List Nat) (used : Nat) :
    sizes.foldl (fun total size => total + max size 1) used =
      used + (sizes.map (max 1)).sum := by
  induction sizes generalizing used with
  | nil => simp
  | cons size rest ih =>
    simp [ih, Nat.max_comm size 1, Nat.add_assoc]

/-- The source check fixes the checked fold and the call order. Each
component admits its whole input before execution, including on recursion
through the supplied engine. This counts inputs, with no timing claim for
the implementation of a single native operation. -/
theorem component_work (sizes : List Nat) :
    Captured.nativeWork sizes = nativeWork sizes := by
  simp [Captured.nativeWork, nativeWork, fold_sum, Nat.max_comm]

end RuntimeBudget.Native
