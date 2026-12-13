import src.shacl.RdfPath

namespace RDF.PathValueCases
open Paths
private def x := Term.resource (.iri "absent")
private def p := Path.pred "p"
theorem absent_focus : values [] x (.optional p) = [x] ∧ values [] x p = [] := by decide

theorem composite : nullable (.seq (.inverse (.star p)) (.plus (.optional p))) = true ∧
    nullable (.seq (.optional p) p) = false ∧ nullable (.alt p (.star p)) = true := by decide

theorem inverse_order :
    orient (.inverse (.seq p (.pred "q"))) false =
      .seq (.inverse (.pred "q")) (.inverse p) := by decide

end RDF.PathValueCases
