import DecisionRust
import src.engine.Cost

/-! K5. SourceRows consumes a reversed sorted vector from its tail. Count
requested slots at iterator boundaries, including the unread keys. Rayon
sorting, Vec reallocation, P7 compaction and the index sorts are separate
interfaces. In particular shrink_to_fit is a request to the allocator. -/
namespace Cost.Build

theorem countertrim : Captured.trimOrder 9 4 = true := by decide

/-- One pop returns exactly the next occurrence (key and provenance together).
Reversal followed by pops does not permute equal-key occurrences again. -/
theorem pop_order {α : Type} (sorted : List α) (k : Nat) :
    (sorted.drop k).reverse =
      (sorted.drop (k+1)).reverse ++ ((sorted.drop k).take 1).reverse := by
  rw [← List.drop_drop, ← List.reverse_append, List.take_append_drop]

def requested (n : Nat) : Nat → Nat
  | 0 => n
  | k+1 => if Captured.trimOrder n (n-(k+1)) then n-(k+1) else requested n k

theorem schedule (n k : Nat) (valid : k ≤ n) :
    requested n k = orderSlots n (n-k) := by
  induction k with
  | zero => simp only [requested, orderSlots]; grind
  | succ k ih =>
    rw [requested, ih (by omega)]
    simp only [Captured.trimOrder, Bool.or_eq_true, decide_eq_true_eq, orderSlots]
    grind

/-- At most two shrinking requests. No repeat at a third distinct prefix. -/
theorem at_most_two (n a b c : Nat) (ab : a < b) (bc : b < c)
    (ha : Captured.trimOrder n a) (hb : Captured.trimOrder n b) :
    Captured.trimOrder n c = false := by
  simp [Captured.trimOrder] at *
  omega

/-- 20 bytes per retained (quad, occurrence), 16+1+8 per emitted row.
Copied source references include the pending run. The flat input is live
until the iterator is dropped. -/
theorem compact_bound (n k emitted refs copied offsets : Nat) (valid : k ≤ n)
    (rows : emitted ≤ k) (sources : copied ≤ refs) :
    20 * requested n k + 16*emitted + emitted + 8*(emitted+1) +
      4*copied + 4*refs + 8*offsets ≤ compactLimit n refs offsets := by
  rw [schedule n k valid]
  unfold compactLimit orderSlots
  grind

/-- Count the three permutation arrays after dropping the order and flags.
No claim about transient sorting state, library validation or RSS. -/
theorem indexed (q refs : Nat) :
    16*q + 8*(q+1) + 4*refs + (q+7)/8 + 3*(4*q) = indexedBytes q refs := by
  unfold indexedBytes
  omega

end Cost.Build
