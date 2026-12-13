import crates.compiler.src.v4_materialize.Datalog

namespace RDF.DatalogCases
open Datalog

private def a : Atom := ⟨.fixed none, .var "x", .fixed (some (.resource (.iri "p"))), .var "x"⟩
private def r : Rule := ⟨"r", a, [a], [("x", .resource), ("x", .iri)]⟩

theorem both_guards :
    (instantiate r (fun _ => some (.resource (.iri "a")))).isSome = true ∧
    instantiate r (fun _ => some (.resource (.blank "doc" "b"))) = none := by decide

theorem range_restricted :
    validRule r = true ∧ validRule {r with head := {a with o := .var "y"}} = false ∧
    validRule {r with filters := [("y", .iri)]} = false := by decide

end RDF.DatalogCases
