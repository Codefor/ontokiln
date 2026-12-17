import src.shacl.RdfValidation

namespace RDF.ResultCases
open Validation
private def a := Term.resource (.iri "a")
private def b := Term.resource (.iri "b")

private def text := Term.literal (plain "a")
private def base : Violation := ⟨b,b,b,none,none,""⟩
private def results : Job :=
  ⟨b,[.node a,.node text],fun _ x => direct {base with focus := x}
    [[("value",a)],[("value",text)],[("value",a)]]⟩

theorem term_pairs :
    ((report [] [results] none).map fun r => r.violations.length) = some 4 ∧
    report [] [results,⟨a,[.node b],fun _ _ => none⟩] none = none := by decide

end RDF.ResultCases
