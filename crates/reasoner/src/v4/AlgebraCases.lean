import crates.reasoner.src.v4.Algebra

namespace RDF.AlgebraCases
open Algebra
private def x : Row := [("x", .resource (.iri "a"))]
private def y : Row := [("y", .resource (.iri "a"))]

theorem minus_disjoint : minus [x,x] [y,[]] = [x,x] ∧ minus [x] [x] = [] := by decide
theorem bag_count : (join [x,x] [y,y]).length = 4 ∧ select [x,x] ["x"] true = [x] := by decide
theorem unbound : values ["x"] [[none]] = some [[]] ∧
    optional [x] [y] (fun _ => none) = [x] ∧ restrict [x] (fun _ => none) = [] := by decide

end RDF.AlgebraCases
