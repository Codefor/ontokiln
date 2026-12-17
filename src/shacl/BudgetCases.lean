import src.shacl.budget

open ShaclBudget

theorem last_visit : Allows 2 2 1 2 ∧ ¬Allows 2 2 2 2 ∧ ¬Allows 3 2 0 2 ∧
    ¬Allows 0 0 0 0 := by simp [Allows]

namespace VisitCases
open ShaclBudget.Memo

private abbrev Key := Nat × Nat
private def errors : Errors Nat := ⟨10, 20, 30⟩
private def leaf : Body Key Nat Nat := fun s k => (.ok (k.1 + k.2), s)
private def runLeaf := run errors 2 2 leaf

/-- Two nested visits consume the exact budget. A hit still works at
depth/work zero, changing either half of the key produces a miss. -/
theorem reuse :
    let first := run errors 2 2 (fun s _ => runLeaf s (3,4)) empty (1,2)
    let s := first.2
    first.1.toOption = some 7 ∧ s.spent = 2 ∧ s.depth = 0 ∧
    s.cache (1,2) = some 7 ∧ s.cache (3,4) = some 7 ∧
    (run errors 0 0 leaf s (1,2)).1.toOption = some 7 ∧
    (runLeaf s (3,5)).1 = .error 30 ∧ (runLeaf s (5,4)).1 = .error 30 := by
  repeat' apply And.intro
  all_goals rfl

/-- Cycle, depth and body errors all unwind. A completed child survives
its parent's failure. A subsequent attempt must run the failed key again. -/
theorem unwind :
    let cycle := run errors 1 1 (fun s k => run errors 1 1 leaf s k) empty (1,2)
    let deep := run errors 1 1 (fun s _ => run errors 1 1 leaf s (2,2)) empty (1,2)
    let bad := run errors 2 2 (fun s _ => (.error 40,(runLeaf s (3,4)).2)) empty (1,2)
    cycle.1 = .error 10 ∧ cycle.2.depth = 0 ∧ cycle.2.spent = 1 ∧
    deep.1 = .error 20 ∧ deep.2.active (2,2) = false ∧ deep.2.depth = 0 ∧
    bad.1 = .error 40 ∧ bad.2.cache (1,2) = none ∧ bad.2.active (1,2) = false ∧
    bad.2.cache (3,4) = some 7 ∧ bad.2.spent = 2 ∧
    (run errors 1 3 leaf bad.2 (1,2)).1.toOption = some 3 := by
  repeat' apply And.intro
  all_goals rfl
end VisitCases
