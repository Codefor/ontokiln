import src.query.Derived

namespace RDF.DerivedCases
open Derived
private def t : Triple := ⟨.iri "s", "p", .resource (.iri "o")⟩
private def asset : Asset := fun _ => some [t,t]
private def u : Triple := ⟨.iri "s", "p", .resource (.iri "other")⟩

private def iri (s : String) : Term := .resource (.iri s)

private def start : Query :=
  let r := [("p", iri "p"), ("o", iri "o"), ("s", iri "s")]
  ⟨[], [r,r], ["o","s","p"], false, none⟩

private def follow : Query :=
  ⟨[⟨none, .fixed (iri "s"), .fixed (iri "p"), .var "x"⟩], [[]], ["x"], false,
   some [(.var "x", .fixed (iri "next"), .fixed (iri "end")),
         (.var "missing", .fixed (iri "bad"), .var "x")]⟩

private def readBack : Query :=
  ⟨[⟨none, .var "s", .fixed (iri "next"), .var "o"⟩], [[("p", iri "link")]],
    ["s","p","o"], false, none⟩

private def path : List Asset := [start, follow, follow, readBack].map Derived.asset

theorem dependent_chain :
    steps [] [] .closure [] path = some
      [t,t,⟨.iri "o","next",iri "end"⟩,⟨.iri "o","next",iri "end"⟩,⟨.iri "o","link",iri "end"⟩] ∧
    (request [] [] .closure path ⟨5,3⟩).isSome = true ∧
    (request [] [] .closure path ⟨4,3⟩).isSome = false ∧
    (request [] [] .closure path ⟨5,2⟩).isSome = false ∧
    steps [] [] .closure [] ([follow,start,readBack].map Derived.asset) = some [t,t] ∧
    steps [] [] .closure [] [Derived.asset {start with unique := true}] = some [t] ∧
    steps [] [] .closure [] [Derived.asset {start with initial := start.initial ++ [[]]}] = none ∧
    steps [] [] .closure [] [Derived.asset {start with columns := ["s","o"], initial := []}] = none := by
  decide

private def links : List Template :=
  [⟨.var "s", .fixed (iri "via"), .fresh "k"⟩,
   ⟨.fresh "k", .fixed (iri "next"), .fresh "y"⟩,
   ⟨.fresh "y", .fixed (iri "to"), .var "o"⟩]

private def bound : Algebra.Row := [("s", .resource (.blank "input" "0:k")), ("o", iri "o")]

private def link (scope x y : String) : List Triple :=
  [⟨.blank "input" "0:k", "via", .resource (.blank scope x)⟩,
   ⟨.blank scope x, "next", .resource (.blank scope y)⟩,
   ⟨.blank scope y, "to", iri "o"⟩]

theorem fresh_nodes :
    construct "A" links [bound,bound] = link "A" "0:k" "0:y" ++ link "A" "1:k" "1:y" ∧
    construct "B" links [bound] = link "B" "0:k" "0:y" ∧
    (distinct (construct "A" links [bound,bound] ++
      construct "B" links [bound,bound])).length = 12 := by decide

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
