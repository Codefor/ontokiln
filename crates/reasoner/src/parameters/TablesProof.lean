import DecisionRust
import src.engine.ReadContract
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

open RDF RDF.Algebra

/-- Bindings supplied for a VALUES slot bypass the template walker, even
if the decoded IRI itself spells a new parameter. -/
def inject (names : List String) (input : List (List (Option Term)))
    (query : List String) (walk : Unit → Option Bag) :=
  if Captured.columns names query then values query input else walk ()

theorem external_table (names : List String) (xs : List (List (Option Term)))
    (walk : Unit → Option Bag) (ys : Bag) :
    inject names xs names walk = some ys ↔ names.Nodup ∧
      (∀ row ∈ xs, row.length = names.length) ∧
      ys = xs.map (fun row => (names.zip row).filterMap (fun (x,v) => v.map (x,·))) := by
  simpa [inject, Captured.columns] using Product.table_iff names xs ys

theorem correlated_bag (xs : Bag) (rhs : Row → Bag) (cols : List String) (r : Row) :
    (select (Captured.correlate xs (fun l => pairs l (rhs l))) cols false).count r =
      (xs.map fun l => (project (pairs l (rhs l)) cols).count r).sum := by
  simp [Captured.correlate, select, project, List.map_flatMap, List.count_flatMap, Function.comp_def]

theorem public_only (xs : Bag) (rhs : Row → Bag) (cols : List String)
    (dedup : Bool) (r : Row) (name : String) (t : Term)
    (output : r ∈ select (Captured.correlate xs (fun l => pairs l (rhs l))) cols dedup)
    (bound : (name,t) ∈ r) : name ∈ cols := by
  obtain ⟨_,_,_,_,_,rfl⟩ := (Product.lateral_projection xs rhs cols dedup r).mp output
  obtain ⟨x,hx,h⟩ := List.mem_filterMap.mp bound
  simp at h
  grind

theorem optional_fallback (xs ys : Bag) (test : Expr Bool) :
    Captured.correlate xs (fun l =>
      match restrict (pairs l ys) test with
      | [] => [l]
      | candidates => candidates) = Algebra.optional xs ys test := by
  unfold Captured.correlate Algebra.optional
  congr 1
  funext x
  dsimp only
  cases restrict (pairs x ys) test <;> rfl

end CoreV4.AP07
