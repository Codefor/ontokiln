import src.shacl.RdfValidation

namespace RDF.ValidationCases
open Validation
private def a := Term.resource (.iri "a")
private def b := Term.resource (.iri "b")

theorem child_identity : siblings a true [a, a, b, b] = [b] ∧
    siblings a false [a, b] = [] := by decide

end RDF.ValidationCases
