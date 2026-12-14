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

private def atom (pred : String) : Atom :=
  ⟨.fixed none, .fixed (some (.resource (.iri "urn:a"))),
    .fixed (some (.resource (.iri pred))), .var "x"⟩

private def copy : Rule := ⟨"copy", atom "urn:q", [atom "urn:p"], []⟩
private def reverse : Rule :=
  ⟨"reverse", {atom "urn:r" with s := .var "x"}, [atom "urn:q"], []⟩
private def fact (p : String) : Quad := ⟨none, ⟨.iri "urn:a", p, .literal (plain "text")⟩⟩

theorem head_only_term :
    some (.resource (.iri "urn:q")) ∈ domain [fact "urn:p"] [copy] ∧
    some (.resource (.iri "urn:q")) ∉ domain [fact "urn:p"] [] := by decide

/-- The bad subject is first reachable after adding q. A resource guard
must skip that grounding, leaving exactly the original and the copy. -/
theorem bad_after_closure :
    build [fact "urn:p"] [reverse, copy] = none ∧
    build [fact "urn:p"] [{reverse with filters := [("x", .resource)]}, copy] =
      some [fact "urn:p", fact "urn:q"] := by decide +kernel

end RDF.DatalogCases
