import examples.Derivation
import examples.Derivation.Profiles

namespace RDF.ReplayCases
open Datalog Replay

private def iri (x : String) : Value := some (.resource (.iri ("urn:" ++ x)))
private def fact (x y : String) : Quad :=
  ⟨none,⟨.iri ("urn:" ++ x),"urn:p",.resource (.iri ("urn:" ++ y))⟩⟩
private def edge (x y : String) : Atom :=
  ⟨.fixed none,.var x,.fixed (iri "p"),.var y⟩
private def trans : Rule :=
  ⟨"T",edge "x" "z",[edge "x" "y",edge "y" "z"],[("y",.iri)]⟩
private def ctx : Context := ⟨"snapshot",
  [("D1",fact "a" "b"),("D2",fact "b" "c"),("D3",fact "c" "d"),
   ("D4",fact "d" "c"),("D5",fact "a" "c")],[trans]⟩
private def first := Step.leaf "D1" (fact "a" "b")
private def second := Step.leaf "D2" (fact "b" "c")
private def ac := fact "a" "c"
private def applyT (l r : Nat) (mid last : String) : Step :=
  .derive "T" [l,r] [("x",iri "a"),("y",iri mid),("z",iri last)] (fact "a" last)
private def run (steps : List Step) := Replay.check ctx ac ⟨"snapshot",steps⟩ 5

/-- The target is also explicit. Its presence cannot repair an invalid derivation. -/
theorem two_paths :
    run [.leaf "D5" ac] = .accepted ∧
    run [first,second,applyT 0 1 "b" "c"] = .accepted ∧
    run [first,.leaf "D4" (fact "d" "c"),applyT 0 1 "b" "c"] = .invalid ∧
    run [first,second,applyT 1 0 "b" "c"] = .invalid := by decide

theorem chained :
    let steps := [first,second,applyT 0 1 "b" "c",Step.leaf "D3" (fact "c" "d"),
      applyT 2 3 "c" "d"]
    Replay.check ctx (fact "a" "d") ⟨"snapshot",steps⟩ 5 = .accepted ∧
    Replay.check ctx (fact "a" "d") ⟨"snapshot",steps⟩ 4 = .exhausted ∧
    run steps = .invalid := by decide

theorem no_shortcuts :
    run [] = .invalid ∧
    run [.leaf "D2" ac] = .invalid ∧
    run [.leaf "D2" ac,.leaf "D5" ac] = .invalid ∧
    run [first,applyT 0 1 "b" "c"] = .invalid ∧
    run [applyT 1 2 "b" "c",first,second,.leaf "D5" ac] = .invalid ∧
    run [first,second,applyT 0 1 "c" "c"] = .invalid ∧
    Replay.check ctx ac ⟨"stale",[.leaf "D5" ac]⟩ 1 = .invalid ∧
    Replay.check {ctx with rules := [trans,trans]} ac ⟨"snapshot",[.leaf "D5" ac]⟩ 1 = .unsupported := by
  decide

theorem identities :
    let blank (d : String) : Quad := ⟨none,⟨.blank d "b","urn:p",.literal (plain "c")⟩⟩
    let trusted : Context := ⟨"input",[("D1",blank "D1")],[]⟩
    let direct (q : Quad) := Replay.check trusted q ⟨"input",[.leaf "D1" q]⟩ 1
    direct (blank "D1") = .accepted ∧ direct (blank "D2") = .invalid ∧
    direct {blank "D1" with graph := some (.iri "urn:g")} = .invalid ∧
    direct ⟨none,⟨.blank "D1" "b","urn:p",.literal (tagged "c" "fr")⟩⟩ = .invalid := by
  decide

/-- A self-loop can reuse the same asserted leaf in both body positions.
Neither a self-reference to the derived step nor a repeated binding is
legal, even though the claimed fact is present in the trusted input. -/
theorem indexed_trace :
    let q := fact "a" "a"
    let trusted : Context := ⟨"loop",[("D1",q)],[trans]⟩
    let bs := [("x",iri "a"),("y",iri "a"),("z",iri "a")]
    let two (s : Step) := Replay.check trusted q ⟨"loop",[.leaf "D1" q,s]⟩ 2
    two (.derive "T" [0,0] bs q) = .accepted ∧
    two (.derive "T" [0,1] bs q) = .invalid ∧
    two (.derive "T" [0] bs q) = .invalid ∧
    two (.derive "T" [0,0] (("x",iri "a") :: bs) q) = .invalid ∧
    two (.derive "unknown" [0,0] bs q) = .invalid := by decide

/-- Check the exact certificate layouts against the independently projected
RDFS rules. In particular, range keeps its resource guard and property
requires the schema edge first. Rule-list order has no effect on replay. -/
theorem wire_templates :
    let x := Cell.var "x"
    let y := Cell.var "y"
    let a := Cell.var "a"
    let b := Cell.var "b"
    let c := Cell.var "c"
    let p := Cell.var "p"
    let q := Cell.var "q"
    let t := Profiles.iri (Profiles.rdf ++ "type")
    let sub := Profiles.iri (Profiles.rdfs ++ "subClassOf")
    let prop := Profiles.iri (Profiles.rdfs ++ "subPropertyOf")
    let dom := Profiles.iri (Profiles.rdfs ++ "domain")
    let rng := Profiles.iri (Profiles.rdfs ++ "range")
    let atDefault (s p o : Cell) : Atom := ⟨.fixed none,s,p,o⟩
    rdfsRules.map (fun r => (r.id,r.head,r.body,r.filters)) = [
      ("rdfs-v1:type",atDefault x t b,[atDefault x t a,atDefault a sub b],[]),
      ("rdfs-v1:subclass-transitive",atDefault a sub c,[atDefault a sub b,atDefault b sub c],[]),
      ("rdfs-v1:domain",atDefault x t c,[atDefault p dom c,atDefault x p y],[]),
      ("rdfs-v1:range",atDefault y t c,[atDefault p rng c,atDefault x p y],[("y",.resource)]),
      ("rdfs-v1:property",atDefault x q y,[atDefault p prop q,atDefault x p y],[]),
      ("rdfs-v1:subproperty-transitive",atDefault a prop c,[atDefault a prop b,atDefault b prop c],[])]
    := by decide

/-- A user rule may depend on an inferred type, but the same certificate
fails if either rule is absent or its body references are out of order. -/
theorem mixed_profile :
    let t := Profiles.rdf ++ "type"
    let child : Quad := ⟨none,⟨.iri "urn:a",t,.resource (.iri "urn:B")⟩⟩
    let parent : Quad := ⟨none,⟨.iri "urn:a",t,.resource (.iri "urn:C")⟩⟩
    let sub : Quad := ⟨none,⟨.iri "urn:B",Profiles.rdfs ++ "subClassOf",.resource (.iri "urn:C")⟩⟩
    let user : Rule := ⟨"classify",Profiles.atom (.var "s") (.fixed (iri "p")) (.fixed (iri "c")),
      [Profiles.atom (.var "s") (Profiles.iri t) (.fixed (iri "C"))],[]⟩
    let checkChain (rules : List Rule) (refs : List Nat) :=
      let trusted : Context := ⟨"input",[("D1",child),("D2",sub)],rules⟩
      let steps := [Step.leaf "D1" child,Step.leaf "D2" sub,
        Step.derive "rdfs-v1:type" refs [("x",iri "a"),("a",iri "B"),("b",iri "C")] parent,
        Step.derive "classify" [2] [("s",iri "a")] ac]
      Replay.check trusted ac ⟨"input",steps⟩ 4
    checkChain (rdfsRules ++ [user]) [0,1] = .accepted ∧
    checkChain (rdfsRules ++ [user]) [1,0] = .invalid ∧
    checkChain rdfsRules [0,1] = .invalid ∧
    checkChain [user] [0,1] = .invalid := by decide

end RDF.ReplayCases
