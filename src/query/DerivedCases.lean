import src.query.Derived

namespace RDF.DerivedCases
open Derived
private def t : Triple := ⟨.iri "s", "p", .resource (.iri "o")⟩
private def asset : Asset := fun _ => some [t,t]
private def u : Triple := ⟨.iri "s", "p", .resource (.iri "other")⟩

theorem charge_limits :
    charge ⟨1,1⟩ 0 [] t = .accept 1 true ∧
    charge ⟨2,1⟩ 1 [t] t = .accept 2 false ∧
    charge ⟨3,1⟩ 2 [t,t] u = .facts ∧
    charge ⟨1,1⟩ 1 [t] u = .rows ∧
    charge ⟨0,0⟩ 0 [] t = .rows ∧
    charge ⟨2^64-1,1⟩ (2^64-2) [t] t = .accept (2^64-1) false ∧
    charge ⟨2^64-1,1⟩ (2^64-1) [t] t = .overflow := by decide

theorem across_assets :
    (request [] [] .closure [asset,asset] ⟨4,1⟩).isSome = true ∧
    (request [] [] .closure [asset,asset] ⟨3,1⟩).isSome = false ∧
    (request [] [] .closure [] ⟨0,0⟩).isSome = true ∧
    (request [] [] .closure (List.replicate 32 asset) ⟨64,1⟩).isSome = true ∧
    (request [] [] .closure (List.replicate 33 asset) ⟨66,1⟩).isSome = false := by decide

theorem two_limits :
    (request [] [] .closure [asset] ⟨2,1⟩).isSome = true ∧
    (request [] [] .closure [asset] ⟨1,1⟩).isSome = false ∧
    (request [] [] .closure [asset] ⟨2,0⟩).isSome = false := by decide

end RDF.DerivedCases
