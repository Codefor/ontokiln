import DecisionRust
import src.engine.Cost

/-! Control::sort with a probe. The syntax check fixes the pre-scan, both
cursor updates, the two clamped endpoints and the absence of charges in
tail copies and swaps. Traces allow stopping at *any* comparison. Neither
the comparator's cost nor its ordering properties are premises. -/
namespace Cost.Sort

theorem countergrowth : Captured.firstWidth * Captured.growth = 2 := by decide
theorem counterspan : Captured.span 4 = 8 := by decide
theorem counterpass : ¬Captured.mergeMore 8 8 := by decide

/-- The pre-scan starts with adjacent rows 0 and 1 when n ≥ 2. -/
inductive Adjacent (n : Nat) : Nat → Nat → Prop where
  | stop (i) : Adjacent n i 0
  | next {i k} : i < n → Adjacent n (i+1) k → Adjacent n i (k+1)

theorem prescan {n i c : Nat} (h : Adjacent n i c) : c ≤ n-i := by
  induction h <;> omega

inductive Merge (mid hi : Nat) : Nat → Nat → Nat → Prop where
  | stop (l r) : Merge mid hi l r 0
  | left {l r c} : l < mid → r < hi → Merge mid hi (l+1) r c → Merge mid hi l r (c+1)
  | right {l r c} : l < mid → r < hi → Merge mid hi l (r+1) c → Merge mid hi l r (c+1)

theorem merge {mid hi l r c : Nat} (h : Merge mid hi l r c) :
    c ≤ (mid-l) + (hi-r) := by
  induction h <;> omega

def mid (n w lo : Nat) := min (lo+w) n
def high (n w lo : Nat) := min (mid n w lo+w) n

inductive Pass (n w : Nat) : Nat → Nat → Prop where
  | stop (lo) : Pass n w lo 0
  | chunk {lo c rest} : lo < n →
    Merge (mid n w lo) (high n w lo) lo (mid n w lo) c →
    Pass n w (lo + Captured.span w) rest → Pass n w lo (c+rest)

theorem pass {n w lo c : Nat} (h : Pass n w lo c) : c ≤ n-lo := by
  induction h with
  | stop => omega
  | chunk _ hm _ ih =>
    have := merge hm
    unfold high mid at this
    unfold Captured.span at ih
    omega

inductive Rounds (n : Nat) : Nat → Nat → Prop where
  | stop (w) : Rounds n w 0
  | next {w c rest} : Captured.mergeMore w n → Pass n w 0 c →
    Rounds n (w * Captured.growth) rest → Rounds n w (c+rest)

/-- A finite width budget bounds all merge passes, including a partial last pass. -/
theorem rounds {n w c : Nat} (h : Rounds n w c) (fuel : Nat)
    (wide : n ≤ w * 2^fuel) : c ≤ n*fuel := by
  induction h generalizing fuel with
  | stop => omega
  | @next w k rest more part _ ih =>
    simp [Captured.mergeMore] at more
    cases fuel with
    | zero => simp at wide; omega
    | succ f =>
      have eq : w * 2^(f+1) = w * Captured.growth * 2^f := by
        rw [Nat.pow_succ, Nat.mul_comm (2^f), Nat.mul_assoc]
        rfl
      have recBound := ih f (eq ▸ wide)
      have := pass part
      rw [Nat.mul_succ]
      omega

/-- Only the numeric loop operations are projected. A sufficiently small
row count keeps width, both additions and the next chunk offset in range. -/
theorem progress (n w lo maxIndex : Nat) (safe : 3*n ≤ maxIndex)
    (pos : Captured.firstWidth ≤ w) (more : Captured.mergeMore w n) (inside : lo < n) :
    w < w * Captured.growth ∧ w * Captured.growth ≤ maxIndex ∧
    lo < lo + Captured.span w ∧ lo + Captured.span w ≤ maxIndex ∧
    lo+w ≤ maxIndex ∧ mid n w lo + w ≤ maxIndex := by
  simp [Captured.firstWidth, Captured.growth, Captured.span, Captured.mergeMore, mid] at *
  omega

/-- A fast exit skips merge work. All other prefixes use the same upper bound. -/
structure Trace (n : Nat) (fast : Bool) (c : Nat) : Prop where
  witness : ∃ pre rest, Adjacent n 1 pre ∧ Rounds n Captured.firstWidth rest ∧
    (fast → rest = 0) ∧ c = pre + rest

theorem bound {n c : Nat} {fast : Bool} (t : Trace n fast c) :
    c ≤ comparisons n fast ∧ c ≤ comparisons n false := by
  obtain ⟨a,b,h,r,f,e⟩ := t.witness
  have pre := prescan h
  have wide : n ≤ Captured.firstWidth * 2^height n := by
    simp only [Captured.firstWidth, Nat.one_mul, height]
    split
    · simp; omega
    · have := Nat.lt_log2_self (n := n-1); omega
  have := rounds r _ wide
  cases fast <;> simp [comparisons] at * <;> omega

end Cost.Sort
