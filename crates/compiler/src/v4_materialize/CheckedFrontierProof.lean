import DecisionRust
import crates.compiler.src.v4.BuildSortProof

/-! K37. Seed indexing, filtering and installation check before each window.
The projection pins the seed and membership filter, full relation inserts,
the new frontier's start, bounded sorts and the merge cursor. Known facts
use immutable row IDs in the full relation. Bucket IDs are appended in
ascending order. Hash operations, slice partitioning, sorting and the minimum
heap rely on their library contracts. -/
namespace BuildFrontier

theorem counterfrontierwindow :
    Captured.ruleFrontierContinue 4096 false = false ∧
      Captured.ruleFrontierRows 4097 = 4096 ∧
      Captured.ruleSeedRows 4097 false = 0 ∧ Captured.ruleSeedRows 4097 true = 4096 := by decide

theorem seed_window (left : Nat) (live : Bool) :
    Captured.ruleSeedRows left live = seedRows left live := by
  simp [Captured.ruleSeedRows, Captured.ruleFrontierWindow, seedRows, Nat.min_comm]

theorem counterfrontierreserve :
    Captured.ruleFrontierReservation 4096 true = 0 ∧
      Captured.ruleFrontierReservation 4097 true = 4097 := by decide

theorem frontier_reservation (fresh : Nat) (live : Bool) :
    Captured.ruleFrontierReservation fresh live = reserveRows fresh live := by
  cases live with
  | false =>
    simp [Captured.ruleFrontierReservation, reserveRows]
  | true =>
    by_cases wide : 4096 < fresh
    · have notShort : ¬ fresh ≤ 4096 := by omega
      simp [Captured.ruleFrontierReservation, Captured.ruleFrontierReserveGate,
        Captured.ruleFrontierWindow, reserveRows, wide, notShort]
    · have short : fresh ≤ 4096 := by omega
      simp [Captured.ruleFrontierReservation, Captured.ruleFrontierReserveGate,
        Captured.ruleFrontierWindow, reserveRows, wide, short]

theorem counterfrontierrehash :
    Captured.ruleKnownRebuildRequest 8192 4097 12289 16383 = none ∧
      Captured.ruleKnownRebuildRequest 8192 4097 12288 12289 = some 12289 := by decide

theorem known_rebuild_capacity (occupied fresh capacity limit : Nat) :
    Captured.ruleKnownRebuildRequest occupied fresh capacity limit =
      rebuildTarget occupied fresh capacity limit := by
  by_cases within : occupied + fresh ≤ limit
  · have no_overflow : ¬ limit < occupied + fresh := by omega
    by_cases fits : occupied + fresh ≤ capacity
    · have enough : ¬ capacity < occupied + fresh := by omega
      simp [Captured.ruleKnownRebuildRequest, Captured.ruleKnownRebuildFits,
        rebuildTarget, within, no_overflow, fits, enough]
    · have growth : capacity < occupied + fresh := by omega
      simp [Captured.ruleKnownRebuildRequest, Captured.ruleKnownRebuildFits,
        rebuildTarget, within, no_overflow, fits, growth]
  · have overflow : limit < occupied + fresh := by omega
    simp [Captured.ruleKnownRebuildRequest, rebuildTarget, within, overflow]

theorem known_rebuild_window (left : Nat) (live : Bool) :
    Captured.ruleKnownRebuildRows left live = seedRows left live := by
  simp [Captured.ruleKnownRebuildRows, Captured.ruleFrontierWindow, seedRows, Nat.min_comm]

theorem counterfrontierrow :
    Captured.ruleKnownSeedPosition 0 = 0 ∧ Captured.ruleKnownAppendPosition 2 = 2 := by decide

theorem known_row_append {α : Type} (rows : List α) (fact : α) :
    (rows ++ [fact])[Captured.ruleKnownSeedPosition rows.length]? = appendFact rows fact ∧
      (rows ++ [fact])[Captured.ruleKnownAppendPosition rows.length]? = appendFact rows fact ∧
      ∀ id, id < rows.length → (rows ++ [fact])[id]? = rows[id]? := by
  have last : (rows ++ [fact])[rows.length]? = appendFact rows fact := by
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp [appendFact]
  refine ⟨?_, ?_, fun id prior => List.getElem?_append_left prior⟩
  · simpa only [Captured.ruleKnownSeedPosition] using last
  · simpa only [Captured.ruleKnownAppendPosition] using last

private theorem ordered_suffix (ids : List Nat) (first : Nat)
    (ordered : ids.Pairwise (· ≤ ·)) :
    ids.drop ((ids.takeWhile (fun row => decide (row < first))).length) =
      suffixRows ids first := by
  induction ids with
  | nil => rfl
  | cons id rest ih =>
    by_cases before : id < first
    · have excluded : ¬ first ≤ id := by omega
      simpa [List.takeWhile_cons, suffixRows, before, excluded] using ih ordered.of_cons
    · have keep : first ≤ id := by omega
      have keepRest : rest.filter (fun row => decide (first ≤ row)) = rest :=
        List.filter_eq_self.mpr fun row member =>
          decide_eq_true (Nat.le_trans keep (List.rel_of_pairwise_cons ordered member))
      simp [suffixRows, before, keep, keepRest]

theorem indexed_suffix (ids : List Nat) (first : Nat) (ordered : ids.Pairwise (· ≤ ·)) :
    Captured.ruleFrontierIndexSuffix ids first = suffixRows ids first := by
  by_cases zero : first = 0
  · have all : ids.filter (fun row => decide (first ≤ row)) = ids :=
      List.filter_eq_self.mpr fun row _ => decide_eq_true (by omega)
    rw [Captured.ruleFrontierIndexSuffix, ite_eq_left zero, suffixRows, all]
  · simpa [Captured.ruleFrontierIndexSuffix, Captured.ruleFrontierIndexBefore, zero] using
      ordered_suffix ids first ordered

theorem frontier_new_rows {α : Type} (old fresh : List α) :
    Captured.ruleFrontierScan (old ++ fresh) (Captured.ruleFrontierStart old.length) = fresh := by
  simp [Captured.ruleFrontierScan, Captured.ruleFrontierStart]

theorem counterfrontiersuffix :
    Captured.ruleFrontierIndexSuffix [0, 3, 5, 8] 3 = [3, 5, 8] := by decide

theorem visit_gate (processed : Nat) (live : Bool) :
    Captured.ruleFrontierContinue processed live = mayVisit processed live := by
  unfold Captured.ruleFrontierContinue Captured.ruleFrontierWindow mayVisit
  by_cases h : processed % 4096 = 0 <;> simp [h]

theorem window_bound (block : Nat) :
    Captured.ruleFrontierContinue (4096 * block) false = false := by
  simp [visit_gate, mayVisit, Nat.mul_comm 4096 block]

theorem sort_window (left : Nat) (more : 0 < left) :
    Captured.ruleFrontierRows left = sortRows left ∧
      0 < Captured.ruleFrontierRows left ∧ Captured.ruleFrontierRows left ≤ 4096 ∧
      Captured.ruleFrontierRows left ≤ left := by
  simp only [Captured.ruleFrontierRows, Captured.ruleFrontierWindow, sortRows, true_and]
  omega

theorem cursor_step (position endOfRun : Nat) (inside : position < endOfRun) :
    Captured.ruleFrontierCursor position endOfRun = successor position endOfRun := by
  unfold Captured.ruleFrontierCursor successor
  by_cases first : position + 1 < endOfRun
  · have ne : position + 1 ≠ endOfRun := by omega
    simp [first, ne]
  · have last : position + 1 = endOfRun := by omega
    simp [last]

theorem least_head {key : α → Nat} {chosen : α} {runs : List (List α)}
    (ordered : ∀ head tail, head :: tail ∈ runs →
      (head :: tail).Pairwise (fun a b => key a ≤ key b))
    (headMin : ∀ head tail, head :: tail ∈ runs → key chosen ≤ key head) :
    BuildSort.leastKey key chosen runs :=
  BuildSort.least_head ordered headMin

theorem take_preserves {α : Type} (front rest : List (List α)) (x : α) (tail : List α) :
    (front ++ (x :: tail) :: rest).flatten.Perm
      (x :: (front ++ tail :: rest).flatten) := by
  simp only [List.flatten_append, List.flatten_cons, List.cons_append]
  exact List.perm_middle

end BuildFrontier
