import src.shacl.RdfBatch
import src.shacl.report

/-! SHACL §4.5. For a fixed focus, shape, path, component and comparison
property, the identity of a failing ordered comparison includes BOTH terms.
Input terms and the SPARQL comparison are supplied by the caller. A SPARQL
type error is an incomparable pair. An execution failure aborts the visit
before any such rows may be delivered. -/
namespace RDF.Validation.PairReport

abbrev Row := Violation × Term

def ordered (base : Violation) (focus : Term) (compare : Term → Term → Option Bool)
    (xs ys : List Term) : List Row :=
  xs.flatMap fun x =>
    (ys.filter fun y => compare x y != some true).map fun y => (atNode base focus x,y)

theorem ordered_exact (base : Violation) (focus : Term) (cmp : Term → Term → Option Bool)
    (key : Row → String) (xs ys : List Term) (x y : Term) :
    (atNode base focus x, y) ∈
      (ShaclReport.summarize key ([] : List (ShaclReport.Group Term))
        (ordered base focus cmp xs ys)).violations ↔
      x ∈ xs ∧ y ∈ ys ∧ cmp x y ≠ some true := by
  rw [ShaclReport.membership]
  simp [ordered, identity, and_assoc]
  constructor
  · rintro ⟨a, ha, b, hb, hn, rfl, rfl⟩
    exact ⟨ha, hb, hn⟩
  · rintro ⟨hx, hy, hn⟩
    exact ⟨x, hx, y, hy, hn, rfl, rfl⟩

/-- The projection onto only the left value loses an incomparable pair. -/
theorem projection_loses_pair (base : Violation) (focus x y z : Term) (diff : y ≠ z) :
    let rows := ordered base focus (fun _ _ => none) [x] [y,z]
    rows.eraseDups.length = 2 ∧ (rows.map Prod.fst).eraseDups.length = 1 := by
  have distinct : ((atNode base focus x, z) == (atNode base focus x, y)) = false := by
    simp [Ne.symm diff]
  simp [ordered, List.eraseDups, List.eraseDupsBy, List.eraseDupsBy.loop, distinct]

def unequal (xs ys : List Term) : List Term :=
  (xs.filter fun x => !ys.contains x) ++ (ys.filter fun y => !xs.contains y)

theorem unequal_exact (xs ys : List Term) (x : Term) :
    x ∈ unequal xs ys ↔ (x ∈ xs ∧ x ∉ ys) ∨ (x ∈ ys ∧ x ∉ xs) := by
  simp [unequal]

end RDF.Validation.PairReport
