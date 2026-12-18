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

/-- The inverse in the middle cancels. The outer inverse reverses the
whole vector, including the optional step. -/
theorem mixed_vector :
    let q := Path.pred "q"
    let r := Path.pred "r"
    nativeSteps [p,.inverse q,.optional r] true =
      [.optional (.inverse r),q,.inverse p] ∧
    nativeReady (.inverse (.seq p q)) = false ∧
    nativeReady (.seq (.optional (.inverse r)) (.seq q (.inverse p))) = true := by decide

end RDF.PathValueCases
