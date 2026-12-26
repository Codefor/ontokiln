import DecisionRust
import src.engine.Cost
import crates.pack.src.v4.wire_layout.Spec

namespace Cost.Space

/-- Independent linear byte law and P4's existing MIR-level layout contract.
Count offsets and source references separately, even on empty input. -/
theorem wire_exact (t q r d m : Nat) :
    Captured.bodySize t q r d m = body t q r d m ∧
    PackWire.bodyBytes t q r d m = body t q r d m := by
  unfold Captured.bodySize Captured.bitmapSize PackWire.bodyBytes body
  rw [PackWire.bitmap_bytes_eq]
  omega

theorem counterwire : Captured.bodySize 1 9 3 7 11 = 420 := by decide

/-- (number of full segments before the tail, occupancy of the tail).
Before migration the first segment is the flat Vec. In paged mode Rust
moves that Vec into the directory, retaining its entries exactly once. -/
def push (p : Nat × Nat) : Nat × Nat :=
  if p.1 = 0 ∧ p.2 < Captured.pageSize then (0, p.2 + 1)
  else if Captured.newPage p.2 then (p.1 + 1, 1) else (p.1, p.2 + 1)

def after : Nat → Nat × Nat
  | 0 => (0,0)
  | n+1 => push (after n)

theorem counterpage : push (0,512) = (1,1) := by decide

theorem rows (n : Nat) :
    (after n).1 * Captured.pageSize + (after n).2 = n ∧
    (after n).2 ≤ Captured.pageSize ∧ (n ≠ 0 → 0 < (after n).2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [after, push, Captured.newPage, Captured.pageSize] at *
    by_cases h : (after n).1 = 0 ∧ (after n).2 < 512
    · simp [h]; omega
    · by_cases e : (after n).2 = 512 <;> simp [h, e] <;> omega

def logicalSlots (n : Nat) :=
  if n = 0 then 0 else ((after n).1 + 1) * Captured.pageSize

/-- Only full segments beyond the first request a fresh PAGE allocation.
Vec's actual capacity, the directory and pointed-to values are excluded. -/
theorem page_bound (n : Nat) :
    logicalSlots n = slots n ∧ n ≤ slots n ∧ slots n ≤ n + 511 ∧
    (after n).1 * Captured.pageSize ≤ n := by
  have h := rows n
  unfold logicalSlots slots segments
  unfold Captured.pageSize at *
  split <;> omega

/-- AP11 fixes the two pushes per iteration of the allocation loop.
An interrupt may leave only a prefix of the index arrays initialized. -/
theorem sort_bound (n left right row word : Nat) (hl : left ≤ n) (hr : right ≤ n) :
    logicalSlots n * row + (logicalSlots left + logicalSlots right) * word ≤
      sortBytes n row word ∧
    sortBytes n row word ≤ (n + 511) * (row + 2 * word) := by
  rw [(page_bound n).1, (page_bound left).1, (page_bound right).1]
  unfold sortBytes
  constructor
  · rw [Nat.mul_add, ← Nat.mul_assoc]
    apply Nat.add_le_add_left
    apply Nat.mul_le_mul_right
    unfold slots segments
    omega
  · exact Nat.mul_le_mul_right _ (page_bound n).2.2.1

end Cost.Space
