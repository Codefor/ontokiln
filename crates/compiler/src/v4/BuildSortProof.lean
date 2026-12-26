import DecisionRust
import crates.compiler.src.v4.BuildBudget

/-! K31. The production projection fixes the complete source run builder
and its iterator. Rust's slice sort and heap operations supply sorted runs
and the least head. The proof covers the run bound, progress, and why the
least head is a least key even in the presence of equal occurrences. -/
namespace BuildSort

theorem countersortwindow :
    Captured.sourceSortRows 8193 = 8192 ∧ Captured.sourceSortRows 1 = 1 := by decide

theorem run_window (left : Nat) : Captured.sourceSortRows left = runRows left := by rfl

theorem run_progress (left : Nat) (more : 0 < left) :
    0 < Captured.sourceSortRows left ∧
      Captured.sourceSortRows left ≤ left ∧ left - Captured.sourceSortRows left < left := by
  simp only [Captured.sourceSortRows, Captured.sourceSortWindow]
  omega

theorem stop_gate (left : Nat) (live : Bool) :
    Captured.startsSourceRun left live = startsRun left live := by rfl

/-- A run takes a suffix of the asserted storage followed by exactly the
needed inferred rows. The subtraction in the inferred slice is in range. -/
theorem run_partition (asserted inferred : Nat) :
    let limit := Captured.sourceSortRows (asserted + inferred)
    let start := Captured.sourceRunStart asserted limit
    let sourceCount := asserted - start
    let inferredStart := Captured.inferredRunStart inferred limit sourceCount
    start ≤ asserted ∧ limit - sourceCount ≤ inferred ∧
      sourceCount + (inferred - inferredStart) = limit := by
  simp only [Captured.sourceSortRows, Captured.sourceRunStart, Captured.inferredRunStart]
  omega

theorem least_head {key : α → Nat} {chosen : α} {runs : List (List α)}
    (ordered : ∀ head tail, head :: tail ∈ runs →
      (head :: tail).Pairwise (fun a b => key a ≤ key b))
    (headMin : ∀ head tail, head :: tail ∈ runs → key chosen ≤ key head) :
    leastKey key chosen runs := by
  intro run member item present
  cases run with
  | nil => simp at present
  | cons head tail =>
    rcases List.mem_cons.mp present with same | rest
    · exact same ▸ headMin head tail member
    · exact Nat.le_trans (headMin head tail member)
        ((List.pairwise_cons.mp (ordered head tail member)).1 item rest)

end BuildSort
