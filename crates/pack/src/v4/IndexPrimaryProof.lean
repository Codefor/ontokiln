import DecisionRust
import src.engine.Cost
import crates.pack.src.v4.IndexCostProof
import crates.pack.src.v4.IndexRadixProof

/-! K36. The source projection pins the physical graph scan, run admission,
SPO heap keys, head updates, stable passes and output windows. The runtime
supplies each least head and the slice operations. -/
namespace IndexPrimary

theorem graph_limit (count : Nat) :
    Captured.spoGraphRuns count = Cost.spoGraphRuns count := rfl

theorem countergraphlimit :
    Captured.spoGraphRuns 64 = true ∧ Captured.spoGraphRuns 65 = false := by decide

theorem graph_run (a b : Cost.QuadKey) (same : a.g = b.g)
    (physical : Cost.physicalOrder a b) : Cost.spo a b := by
  unfold Cost.physicalOrder Cost.spo Cost.before at *
  omega

theorem stable_columns {α : Type} (row : α → Cost.QuadKey) (a b : α)
    (ordered : IndexRadix.orderedBy (Cost.Index.column Captured.spoSubject ∘ row)
      (IndexRadix.orderedBy (Cost.Index.column Captured.spoPredicate ∘ row)
        (IndexRadix.orderedBy (Cost.Index.column Captured.spoObject ∘ row)
          (fun x y => Cost.physicalOrder (row x) (row y)))) a b) :
    Cost.spo (row a) (row b) := by
  unfold IndexRadix.orderedBy Cost.spo Cost.physicalOrder Cost.before at *
  simp only [Function.comp_apply, Captured.spoSubject, Captured.spoPredicate, Captured.spoObject,
    Cost.Index.column] at ordered
  omega

theorem cursor_step (position endOfRun : Nat) (inside : position < endOfRun) :
    Captured.spoTakeHead position endOfRun = Cost.spoTakeHead position endOfRun ∧
    (Captured.spoTakeHead position endOfRun = none ↔ position + 1 = endOfRun) ∧
    ∀ next, Captured.spoTakeHead position endOfRun = some next →
      position < next ∧ next < endOfRun := by
  refine ⟨by simp [Captured.spoTakeHead, Cost.spoTakeHead], ?_, ?_⟩
  · by_cases h : position + 1 = endOfRun <;> simp [Captured.spoTakeHead, h]
  · intro next h
    by_cases last : position + 1 = endOfRun
    · simp [Captured.spoTakeHead, last] at h
    · simp [Captured.spoTakeHead, last] at h
      omega

/-- At each step the selected head precedes every remaining row, assuming
the other heads supplied by the heap are ordered by the same rank. -/
theorem least_head {α : Type} (rank : α → Nat) (head : α) (runs : List (List α))
    (sorted : ∀ run ∈ runs, run.Pairwise (fun a b => rank a ≤ rank b))
    (minimal : ∀ first rest, first :: rest ∈ runs → rank head ≤ rank first) :
    ∀ run ∈ runs, ∀ row ∈ run, rank head ≤ rank row := by
  intro run member row seen
  cases run with
  | nil => simp at seen
  | cons first rest =>
    rcases List.mem_cons.mp seen with rfl | trailing
    · exact minimal _ _ member
    · exact Nat.le_trans (minimal _ _ member)
        ((List.pairwise_cons.mp (sorted _ member)).1 _ trailing)

/-- Writing a head consumes its one occurrence and preserves all rows in the
remaining runs. This relation is applied at every output window. -/
theorem take_preserves {α : Type} (front rest : List (List α)) (x : α) (tail : List α) :
    (front ++ (x :: tail) :: rest).flatten.Perm
      (x :: (front ++ tail :: rest).flatten) := by
  simp only [List.flatten_append, List.flatten_cons, List.cons_append]
  exact List.perm_middle

end IndexPrimary
