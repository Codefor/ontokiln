import src.shacl.RdfValidation

namespace RDF.ValidationCases
open Validation
private def a := Term.resource (.iri "a")
private def b := Term.resource (.iri "b")

theorem child_identity : siblings a true [a, a, b, b] = [b] ∧
    siblings a false [a, b] = [] := by decide

theorem sibling_failure :
    qualifies true [some true, none] id = none ∧
    qualifies true [none, some true] id = none ∧
    qualifies false [none] id = none ∧
    qualifies true [some false, some true] id = some false ∧
    qualifies true [some false] id = some true ∧
    qualifies false [] (fun (_ : Bool) => none) = some false := by decide

end RDF.ValidationCases
