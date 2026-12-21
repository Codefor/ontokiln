import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP07

theorem table (width distinct : Nat) (unique : Bool) (rows : List Nat) :
    ((!Captured.badHeader width distinct unique) && rows.all (fun n => !Captured.badRow width n)) =
      ContractDecisions.acceptsTable width distinct unique rows := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.badHeader, Captured.badRow, ContractDecisions.acceptsTable, Nat.pos_iff_ne_zero, and_assoc]

theorem columns (table query : List String) :
    Captured.columns table query = true ↔ table = query := by
  simp [Captured.columns]

theorem counter07 : Captured.columns ["x","y"] ["y","x"] = false := by decide

end CoreV4.AP07
