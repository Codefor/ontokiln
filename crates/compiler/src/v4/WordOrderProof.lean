import DecisionRust
import crates.compiler.src.v4.WordOrder

/-! K39. The projection checks the prefix scan, zero-filled big-endian
key, complete comparison on ties, run windows, merge reads and writes,
and streaming of every row's original metadata. Copying the left run
allows writes before the live right cursor. Standard slice and integer
operations provide byte comparison and copying. -/
namespace WordOrder

theorem counterwordwindow : Captured.wordSortRows 4097 = 4096 := by decide
theorem counterwordoutput : Captured.wordOutputAdvance = 1 := by decide

theorem key_width : Captured.wordKeyBytes = 8 := rfl

theorem window_rows (left : Nat) :
    Captured.wordSortRows left = windowRows left ∧
      Captured.wordSortRows left ≤ 4096 ∧ Captured.wordSortRows left ≤ left := by
  simp only [Captured.wordSortRows, Captured.wordSortWindow, windowRows, true_and]
  omega

theorem merge_cursor (left middle right length : Nat) (smaller : Bool)
    (leftBound : left ≤ middle)
    (rightBound : right ≤ length) (nonempty : left < middle ∨ right < length) :
    if Captured.wordTakeLeft left middle right length smaller then left < middle
    else right < length := by
  unfold Captured.wordTakeLeft
  by_cases exhausted : right = length
  · simp [exhausted]
    omega
  · by_cases leftOpen : left < middle
    · cases smaller <;> simp [exhausted, leftOpen] <;> omega
    · simp [exhausted, leftOpen]
      omega

theorem merge_alignment (left middle right : Nat) (fromLeft : Bool) (openRight : middle ≤ right) :
    (left < middle → mergeOutput left middle right < right) ∧
    (left = middle → mergeOutput left middle right = right) ∧
    mergeOutput left middle right + Captured.wordOutputAdvance =
      (if fromLeft then mergeOutput (left + 1) middle right else mergeOutput left middle (right + 1)) := by
  cases fromLeft <;> simp [mergeOutput, Captured.wordOutputAdvance] <;> omega

theorem merge_rows {α : Type} (le : α → α → Bool)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a)
    (left right : List α) (l : left.Pairwise (fun a b => le a b = true))
    (r : right.Pairwise (fun a b => le a b = true)) :
    (List.merge left right le).Perm (left ++ right) ∧
      (List.merge left right le).Pairwise (fun a b => le a b = true) :=
  ⟨List.merge_perm_append le, List.pairwise_merge trans total left right l r⟩

private theorem unpad (width : Nat) (left right : List Nat)
    (before : List.Lex (· < ·) (pad width left) (pad width right)) :
    List.Lex (· < ·) left right := by
  induction width generalizing left right with
  | zero => cases before
  | succ width ih =>
    cases left with
    | nil =>
      cases right with
      | nil => exact False.elim (List.lex_irrefl Nat.lt_irrefl _ before)
      | cons b rest => exact .nil
    | cons a tail =>
      cases right with
      | nil =>
        simp only [pad] at before
        cases before with
        | rel less => omega
        | cons rest => exact False.elim (List.not_lex_nil (ih tail [] rest))
      | cons b rest =>
        simp only [pad] at before
        cases before with
        | rel less => exact .rel less
        | cons tailBefore => exact .cons (ih tail rest tailBefore)

theorem prefix_order (common left right : List Nat)
    (before : List.Lex (· < ·) (pad Captured.wordKeyBytes left)
      (pad Captured.wordKeyBytes right)) :
    List.Lex (· < ·) (common ++ left) (common ++ right) := by
  have ordered := unpad Captured.wordKeyBytes left right before
  induction common with
  | nil => exact ordered
  | cons head tail ih => exact .cons ih

theorem publication (allocated stayedLive : Bool) :
    Captured.wordPublishes allocated stayedLive = publishes allocated stayedLive := rfl

end WordOrder
