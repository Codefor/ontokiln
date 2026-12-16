import crates.reasoner.src.v4.Probes

namespace RDF.ProbeCases
open Algebra

private def iri (s : String) := Term.resource (.iri s)
private def input : Row := [("g",iri "a"), ("x",iri "s"), ("p",iri "p"), ("z",iri "z")]
private def pat : Pattern := ⟨some (.var "g"), .var "x", .var "p", .var "z"⟩
private def t := Triple.mk (.iri "s") "p" (iri "z")
private def foreign := Triple.mk (.iri "s") "p" (iri "foreign")
private def rows : Data := ⟨[t], [(.iri "a",t),(.iri "b",t)]⟩

theorem narrowed :
    let k := specialize input pat
    acceptsNamed k (k.graph.getD (.var "unbound")) (.iri "a",t) ∧
    ¬ acceptsNamed k (k.graph.getD (.var "unbound")) (.iri "b",t) ∧
    ¬ acceptsTriple k {t with subject := .iri "z"} ∧
    ¬ acceptsTriple k {t with predicate := "other"} ∧
    ¬ acceptsTriple k foreign ∧
    acceptsTriple (specialize [] pat) foreign ∧
    ¬ acceptsTriple (specialize input {pat with o := .fixed (iri "foreign")}) t := by decide

theorem dependent_join :
    let next := {pat with graph := none, s := .var "z"}
    let d := {rows with graph := [⟨.iri "z","p",iri "z"⟩,t]}
    nested d [pat,next] [input,input] = [input,input] ∧
    (nested d [pat,next] [[]]).length = 2 ∧
    nested d [pat,next] [[("g",iri "missing")]] = [] ∧
    nested d [pat] [] = [] ∧ nested d [] [input,input] = [input,input] := by decide

theorem overlay_scope :
    let k := {pat with graph := none, o := .fixed (iri "foreign")}
    let q := Quad.mk (some (.iri "a")) t
    let d := data [q] [] .closure [foreign,t,foreign]
    overlayRows [t] [foreign,t,foreign] pat = [t,foreign] ∧
    overlayRows [] [foreign,t,foreign] k = [foreign] ∧
    probe d [("z",iri "foreign")] pat = [] ∧
    (probe d [("z",iri "foreign")] k).length = 1 ∧
    (probe d [] {pat with graph := none}).length = 2 := by decide

theorem enumeration :
    Enumeration [] [] ∧ Enumeration [t,foreign,t] [t,foreign] ∧
    Enumeration [t,foreign,t] [foreign,t] ∧ ¬ Enumeration [t,foreign,t] [t] ∧
    ¬ Enumeration [t] [t,foreign] ∧ ¬ Enumeration [t,t] [t,t] := by
  unfold Enumeration
  decide

end RDF.ProbeCases
