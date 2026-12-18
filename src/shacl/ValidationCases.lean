import src.shacl.RdfValidation

namespace RDF.ValidationCases
open Validation
private def a := Term.resource (.iri "a")
private def b := Term.resource (.iri "b")

theorem child_identity : siblings a true [a, a, b, b] = [b] ∧
    siblings a false [a, b] = [] := by decide

private def property (parent prop : String) : Triple :=
  ⟨.iri parent,"http://www.w3.org/ns/shacl#property",.resource (.iri prop)⟩

private def childEdge (prop : String) (child : Term) : Triple :=
  ⟨.iri prop,"http://www.w3.org/ns/shacl#qualifiedValueShape",child⟩

/-- P has two parents. Q and P have different paths. S repeats the
current child, T repeats Q's child, and U has no parent shared with P. -/
private def shapes : Graph := [
  property "Left" "P", property "Left" "Q", property "Left" "S", property "Left" "T",
  property "Right" "P", property "Right" "R",
  property "Elsewhere" "U",
  ⟨.iri "P","http://www.w3.org/ns/shacl#path",.resource (.iri "p")⟩,
  ⟨.iri "Q","http://www.w3.org/ns/shacl#path",.resource (.iri "q")⟩,
  childEdge "P" a, childEdge "Q" b, childEdge "S" a, childEdge "T" b,
  childEdge "R" (.resource (.iri "c")), childEdge "U" (.resource (.iri "d"))]

theorem sibling_parents :
    let p := Term.resource (.iri "P")
    let found := graphSiblings shapes p a true
    found.length = 2 ∧ b ∈ found ∧ .resource (.iri "c") ∈ found ∧
    a ∉ found ∧ .resource (.iri "d") ∉ found ∧ graphSiblings shapes p a false = [] := by
  decide

private theorem sortTwo (x y : Term) (cmp : Term → Term → Bool) :
    [x,y].mergeSort cmp = if cmp x y then [x,y] else [y,x] := by
  rw [List.mergeSort.eq_3]
  simp [List.MergeSort.Internal.splitInTwo, List.merge.eq_3]

/-- Reversing the graph or sharing a child across two properties does not
change visitation order. Changing the key order does change it. -/
theorem sibling_order :
    let p := Term.resource (.iri "P")
    let c := Term.resource (.iri "c")
    let first := fun t => if t = b then "<urn:A>" else "<urn:Z>"
    let last := fun t => if t = b then "<urn:Z>" else "<urn:A>"
    orderedSiblings first shapes p a true = [b,c] ∧
    orderedSiblings first shapes.reverse p a true = [b,c] ∧
    orderedSiblings last shapes p a true = [c,b] ∧
    orderedSiblings last shapes p a false = [] := by
  let p := Term.resource (.iri "P")
  let c := Term.resource (.iri "c")
  have f : graphSiblings shapes p a true = [b,c] := by decide
  have r : graphSiblings shapes.reverse p a true = [c,b] := by decide
  have off : graphSiblings shapes p a false = [] := by decide
  dsimp only [p,c] at f r off
  simp only [orderedSiblings,f,r,off,sortTwo,List.mergeSort_nil]
  decide

theorem sibling_failure :
    qualifies true [some true, none] id = none ∧
    qualifies true [none, some true] id = none ∧
    qualifies false [none] id = none ∧
    qualifies true [some false, some true] id = some false ∧
    qualifies true [some false] id = some true ∧
    qualifies false [] (fun (_ : Bool) => none) = some false := by decide

end RDF.ValidationCases
