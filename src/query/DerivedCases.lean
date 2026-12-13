import src.query.Derived

namespace RDF.DerivedCases
open Derived
private def t : Triple := ⟨.iri "s", "p", .resource (.iri "o")⟩
private def asset : Asset := fun _ => some [t,t]

theorem two_limits :
    (request [] [] .closure [asset] ⟨2,1⟩).isSome = true ∧
    (request [] [] .closure [asset] ⟨1,1⟩).isSome = false ∧
    (request [] [] .closure [asset] ⟨2,0⟩).isSome = false := by decide

end RDF.DerivedCases
