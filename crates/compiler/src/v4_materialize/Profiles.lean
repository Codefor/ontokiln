import crates.compiler.src.v4_materialize.Datalog

/-! Parsed profiles. Only the supported entailments are included.
OWL property lists are axioms in the asserted physical default graph. -/
namespace RDF.Profiles
open Datalog

def rdf := "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
def rdfs := "http://www.w3.org/2000/01/rdf-schema#"
def owl := "http://www.w3.org/2002/07/owl#"

def iri (p : String) : Cell := .fixed (some (.resource (.iri p)))
def atom (s p o : Cell) : Atom := ⟨.fixed none, s, p, o⟩

private def ax (id : String) (head : Atom) (body : List Atom)
    (guards : List (String × Kind) := []) : Rule :=
  ⟨"rdfs-v1:" ++ id, head, body, guards⟩

def schema : List Rule :=
  let x := Cell.var "x"
  let y := Cell.var "y"
  let z := Cell.var "z"
  let p := Cell.var "p"
  let q := Cell.var "q"
  let t := iri (rdf ++ "type")
  let sub := iri (rdfs ++ "subClassOf")
  let prop := iri (rdfs ++ "subPropertyOf")
  [ax "type" (atom x t z) [atom x t y, atom y sub z],
   ax "subclass-transitive" (atom x sub z) [atom x sub y, atom y sub z],
   ax "domain" (atom x t z) [atom x p y, atom p (iri (rdfs ++ "domain")) z],
   ax "range" (atom y t z) [atom x p y, atom p (iri (rdfs ++ "range")) z] [("y", .resource)],
   ax "property" (atom x q y) [atom x p y, atom p prop q],
   ax "subproperty-transitive" (atom x prop z) [atom x prop y, atom y prop z]]

def inverses : List Rule :=
  let x := Cell.var "x"
  let y := Cell.var "y"
  let p := Cell.var "p"
  let q := Cell.var "q"
  let inverse := atom p (iri (owl ++ "inverseOf")) q
  let sym := atom p (iri (rdf ++ "type")) (iri (owl ++ "SymmetricProperty"))
  let guards := [("p", Kind.iri), ("q", .iri), ("y", .resource)]
  [ax "inverse-forward" (atom y q x) [inverse, atom x p y] guards,
   ax "inverse-reverse" (atom y p x) [inverse, atom x q y] guards,
   ax "symmetric" (atom y p x) [sym, atom x p y] [("y", .resource)]]

structure Step where
  predicate : String
  reversed : Bool
  deriving DecidableEq

private def only (seed : List Quad) (s : Resource) (p : String) : Option Term :=
  match distinct (seed.filterMap fun q =>
    if q.graph = none ∧ q.triple.subject = s ∧ q.triple.predicate = p then
      some q.triple.object else none) with
  | [o] => some o
  | _ => none

def chain (seed : List Quad) (cursor : Term) (fuel : Nat) : Option (List Step) := do
  if cursor = .resource (.iri (rdf ++ "nil")) then return []
  let .resource (.blank d b) := cursor | none
  let n := Resource.blank d b
  match fuel with
  | 0 => none
  | k+1 =>
    let item ← only seed n (rdf ++ "first")
    let step ← match item with
      | .resource (.iri p) => some (Step.mk p false)
      | .resource (.blank doc name) => do
        let .resource (.iri p) ← only seed (.blank doc name) (owl ++ "inverseOf") | none
        some (Step.mk p true)
      | _ => none
    let next ← only seed n (rdf ++ "rest")
    return step :: (← chain seed next k)

private def pathRule (i : Nat) (p : String) (steps : List Step) : Rule :=
  let v := fun j => Cell.var ("v" ++ toString (j : Nat))
  let edges := steps.zipIdx.map fun (e, j) =>
    if e.reversed then atom (v (j+1)) (iri e.predicate) (v j)
    else atom (v j) (iri e.predicate) (v (j+1))
  let guards := steps.zipIdx.filterMap fun (e, j) =>
    if e.reversed then some ("v" ++ toString j, Kind.resource) else none
  ⟨"chain:" ++ toString i, atom (v 0) (iri p) (v steps.length), edges, guards⟩

def paths (seed : List Quad) : Option (List Rule) := do
  let axioms := seed.filter fun q => q.triple.predicate == owl ++ "propertyChainAxiom"
  let chains ← axioms.mapM fun q => do
    guard q.graph.isNone
    let .iri p := q.triple.subject | none
    let steps ← chain seed q.triple.object 16
    guard (!steps.isEmpty)
    return (p, steps)
  return (distinct chains).zipIdx.map fun ((p, steps), i) => pathRule i p steps

inductive Profile where
  | off | datalog | supported | extended

/-- Internal names for generated paths are local, not the serialized recipe. -/
def compile (seed : List Quad) (profile : Profile) (user : List Rule) : Option (List Quad) := do
  match profile with
  | .off => if user.isEmpty then some (distinct seed) else none
  | .datalog => build seed user
  | .supported => build seed (schema ++ user)
  | .extended =>
    let generated ← paths seed
    guard (valid (schema ++ inverses ++ user))
    let localRules := user.map fun r => { r with id := "user:" ++ r.id }
    build seed (schema ++ inverses ++ generated ++ localRules)

theorem disabled (seed : List Quad) (user : List Rule) :
    compile seed .off user = none ↔ user ≠ [] := by
  cases user <;> simp [compile]

end RDF.Profiles
