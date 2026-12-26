import DecisionRust
import src.engine.Cost

/-! K25. Each completed mandatory root contributes a block with a fixed
projection and a surviving count. The executor, slot binding and slice
must supply those blocks in traversal order. -/
namespace Cost.Blocks

theorem counterblocksize : Captured.blockBytes 1 3 = 36 := by decide
theorem counterstable : Captured.preferBlocks false 12 16 = false := by decide
theorem countercopies : Captured.copies 5 8 = 3 := by decide
theorem counterdecode : Captured.repeats 7 1 = 4294967303 := by decide

theorem price (cols roots : Nat) :
    Captured.blockBytes cols roots = blockBytes cols roots := by
  unfold Captured.blockBytes blockBytes
  rw [Nat.mul_comm roots]
  congr 1
  omega

theorem choice (stable : Bool) (cols roots flat : Nat) :
    Captured.preferBlocks stable (Captured.blockBytes cols roots) flat =
      preferBlocks stable cols roots flat := by
  rw [price]
  simp [Captured.preferBlocks, preferBlocks]

theorem capacity (cols written roots : Nat) (h : written ≤ roots) :
    blockBytes cols written ≤ Captured.blockBytes cols roots := by
  rw [price]
  exact Nat.mul_le_mul_right _ h

theorem machine (cols roots : Nat) (hc : cols ≤ 64) (hr : roots < 2^32) :
    Captured.blockBytes cols roots < 2^64 := by
  rw [price]
  unfold blockBytes
  have := Nat.mul_le_mul_left roots (show 8 + 4 * cols ≤ 264 by omega)
  omega

theorem delta (prior current : Nat) (h : prior ≤ current) :
    prior + Captured.copies prior current = current := by
  unfold Captured.copies
  omega

theorem words (n : Nat) (h : n < 2^64) :
    Captured.blockLow n < 2^32 ∧ Captured.blockHigh n < 2^32 := by
  unfold Captured.blockLow Captured.blockHigh
  omega

theorem restore (n : Nat) :
    Captured.repeats (Captured.blockLow n) (Captured.blockHigh n) = n := by
  unfold Captured.repeats Captured.blockLow Captured.blockHigh
  omega

def encode (blocks : List (List Nat × Nat)) :=
  (blocks.filter (fun b => b.2 != 0)).map fun (row,n) =>
    (row, Captured.blockLow n, Captured.blockHigh n)

def expand (entries : List (List Nat × Nat × Nat)) :=
  entries.flatMap fun (row, lo, hi) => List.replicate (Captured.repeats lo hi) row

theorem storage (cols roots : Nat) (blocks : List (List Nat × Nat))
    (bound : blocks.length ≤ roots) :
    blockBytes cols (encode blocks).length ≤ Captured.blockBytes cols roots := by
  apply capacity
  unfold encode
  rw [List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) bound

theorem productive (blocks : List (List Nat × Nat)) :
    (encode blocks).length ≤ (projectedBag blocks).length := by
  induction blocks with
  | nil => exact Nat.le_refl 0
  | cons b bs ih =>
    obtain ⟨row,n⟩ := b
    unfold encode projectedBag at *
    cases n <;> simp at * <;> omega

theorem sliced (cols roots limit : Nat) (blocks : List (List Nat × Nat))
    (bound : blocks.length ≤ roots) (slice : (projectedBag blocks).length ≤ limit) :
    blockBytes cols (encode blocks).length ≤ Captured.blockBytes cols (min roots limit) := by
  apply capacity
  rw [Nat.le_min]
  constructor
  · unfold encode
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) bound
  · exact Nat.le_trans (productive blocks) slice

theorem ordered (blocks : List (List Nat × Nat)) :
    expand (encode blocks) = projectedBag blocks := by
  induction blocks with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨row,n⟩ := b
    unfold encode expand projectedBag at *
    cases n <;> simp [restore, ih]

end Cost.Blocks
