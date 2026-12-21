import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP10

theorem exact_edge (s p o x y z : Nat) :
    Captured.sameEdge s p o x y z = ContractDecisions.sameEdge s p o x y z := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.sameEdge, ContractDecisions.sameEdge, Option.all, and_assoc]

/-- Never merge two physical rows merely because their SPOs agree. -/
theorem physical {α : Type} (rows : List α) (s p o : Nat) (key : α → Nat × Nat × Nat) :
    rows.filter (fun r => Captured.sameEdge s p o (key r).1 (key r).2.1 (key r).2.2) =
    rows.filter (fun r => decide ((s,p,o) = key r)) := by
  induction rows with
  | nil => rfl
  | cons h t ih =>
    simp only [List.filter_cons, ih]
    rw [exact_edge]
    simp [ContractDecisions.sameEdge, Prod.ext_iff]

theorem counter10 : Captured.sameEdge 1 2 3 1 2 4 = false := by decide

end CoreV4.AP10
