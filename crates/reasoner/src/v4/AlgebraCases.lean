import crates.reasoner.src.v4.Algebra

namespace RDF.AlgebraCases
open Algebra
private def x : Row := [("x", .resource (.iri "a"))]
private def y : Row := [("y", .resource (.iri "a"))]

theorem minus_disjoint : minus [x,x] [y,[]] = [x,x] ∧ minus [x] [x] = [] := by decide
theorem bag_count : (join [x,x] [y,y]).length = 4 ∧ select [x,x] ["x"] true = [x] := by decide
theorem unbound : values ["x"] [[none]] = some [[]] ∧
    optional [x] [y] (fun _ => none) = [x] ∧ restrict [x] (fun _ => none) = [] := by decide

private def edge (g : Option Resource) (p : String) : Quad :=
  ⟨g, ⟨.iri "s",p,.resource (.iri "o")⟩⟩
private def a := Resource.iri "a"
private def b := Resource.iri "b"
private def seed := [edge none "p", edge (some a) "p", edge (some a) "q"]
private def inferred := [edge (some b) "p", edge (some a) "p"]
private def pat (g : Option Slot) (p : String) : Pattern :=
  ⟨g,.var "s",.fixed (.resource (.iri p)),.var "o"⟩
private def allGraphs := data seed inferred .closure
private def named := pat (some (.var "g")) "p"

theorem catalog_views :
    graphBindings allGraphs (.var "g") = [[("g",.resource b)],[("g",.resource a)]] ∧
    graphBindings (data seed inferred .inferred) (.var "g") = [[("g",.resource b)]] ∧
    graphBindings (data seed inferred .asserted) (.fixed (.resource b)) = [] ∧
    graphBindings (data [] [] .closure [(edge none "p").triple]) (.var "g") = [] := by decide

theorem mixed_graphs :
    select (bgp allGraphs [pat none "p", named]) ["g"] =
      [[("g",.resource b)],[("g",.resource a)]] ∧
    select (bgp allGraphs [named]) ["s"] =
      [[("s",.resource (.iri "s"))],[("s",.resource (.iri "s"))]] ∧
    select (bgp allGraphs [named]) ["s"] true = [[("s",.resource (.iri "s"))]] := by decide

theorem graph_correlation :
    select (bgp allGraphs [named, pat (some (.var "g")) "q"]) ["g"] = [[("g",.resource a)]] ∧
    bgp allGraphs [pat (some (.fixed (.resource b))) "q"] = [] ∧
    bgp allGraphs [named] [[("g",.resource (.iri "missing"))]] = [] ∧
    bgp allGraphs [pat (some (.var "s")) "p"] = [] := by decide

private def iri (name : String) := Slot.fixed (.resource (.iri name))
private def triple := (edge none "p").triple
private def request : Pattern := ⟨some (iri "a"),iri "s",iri "p",iri "o"⟩

theorem constant_columns :
    acceptsTriple request triple = true ∧
    acceptsTriple {request with s := iri "o"} triple = false ∧
    acceptsTriple {request with p := iri "q"} triple = false ∧
    acceptsTriple {request with o := iri "s"} triple = false ∧
    acceptsTriple {request with s := .fixed (.literal (plain "s"))} triple = false := by decide

theorem constant_graph :
    allGraphs.named.filter (acceptsNamed request (iri "a")) = [(a,triple)] ∧
    allGraphs.named.filter (acceptsNamed request (iri "missing")) = [] ∧
    (allGraphs.named.filter (acceptsNamed request (.var "g"))).length = 2 := by decide

theorem repeated_slot :
    let p := {request with s := .var "x", o := .var "x"}
    acceptsTriple p triple = true ∧ matchTriple p [] triple = none ∧
    matchTriple p [] {triple with object := .resource (.iri "s")} =
      some [("x",.resource (.iri "s"))] := by decide

end RDF.AlgebraCases
