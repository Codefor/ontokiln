import src.engine.Reference
import crates.compiler.src.v4_materialize.Profiles

/-! Small graphs including disconnected vertices, self loops, diamonds
and cycles. Build every answer from the ungrounded reference program. -/
namespace RDF.KernelVectors
open Algebra Datalog Profiles Reference

def node (x : String) := Term.resource (.iri ("urn:" ++ x))
def edge (a p b : String) : Quad := ⟨none, ⟨.iri ("urn:" ++ a), "urn:" ++ p, node b⟩⟩
def edges := [edge "a" "p" "b", edge "b" "p" "a", edge "a" "p" "c",
  edge "b" "p" "c", edge "c" "p" "c", edge "c" "p" "a"]

def ruleAtom (s p o : String) := atom (.var s) (iri ("urn:" ++ p)) (.var o)

def rules : List Rule :=
  [⟨"loop", ruleAtom "x" "loop" "x", [ruleAtom "x" "r" "x"], []⟩,
   ⟨"step", ruleAtom "x" "r" "z", [ruleAtom "x" "r" "y", ruleAtom "y" "p" "z"],
      [("y", .resource), ("z", .iri)]⟩,
   ⟨"base", ruleAtom "x" "r" "y", [ruleAtom "x" "p" "y"], []⟩]

def pat (x p y : String) : Pattern := ⟨none, .var x, .fixed (node p), .var y⟩
def xy := pat "x" "p" "y"
def yz := pat "y" "p" "z"

private def symbol : Option Term → String
  | none => "_"
  | some (.resource (.iri iri)) => (iri.drop 4).toString
  | _ => "?"

private def bag (cols : List String) (xs : Bag) :=
  let words := xs.map fun row => String.join (cols.map fun k => symbol (row.lookup k))
  if words.isEmpty then "-" else String.intercalate "," words.mergeSort

private def bit (b : Bool) := if b then "1" else "0"

private def paths : List (Paths.Path × String) :=
  let p := Paths.Path.pred "urn:p"
  [(.seq p p, "c"), (.inverse p, "c"), (.alt p (.inverse p), "b"),
   (.optional p, "a"), (.star p, "c"), (.plus p, "a"), (.pred "urn:r", "c")]

private def checks (rows : Engine) : Option String := do
  let answers ← paths.mapM fun (path, target) =>
    validate rows [.node (node "a")] none
      (Validation.shape (some path) [Validation.hasValue (node target)])
  return String.join (answers.map bit)

private def scenario (mask : Nat) : Option String := do
  let seed := edges.zipIdx.filterMap fun (q, i) => if mask.testBit i then some ("A", q) else none
  let rows ← Reference.build seed rules
  let table := Image.tablesFor rows
  let restored ← deliver table rows
  let d := data (Reference.seed restored) (allFacts restored) .closure
  let direct := scan d xy
  let second := scan d yz
  let tableRows ← values ["x"] [[some (node "a")], [some (node "a")], [some (node "b")]]
  let correlated := lateral tableRows (fun l => optional [l] direct)
  let derived : Derived.Asset := fun current =>
    some (Derived.construct "construct" [⟨.var "x", .fixed (node "t"), .var "y"⟩]
      (scan current (pat "x" "r" "y")))
  let overlay ← Derived.request (Reference.seed restored) (allFacts restored) .closure
    [derived] ⟨9, 9⟩
  let groups := (group direct ["x"]).map fun (r, g) =>
    symbol (r.lookup "x") ++ toString (count g (fun row => row.lookup "y"))
  return String.intercalate "\t" [toString mask,
    bag ["x","y"] (scan d (pat "x" "r" "y")), bag ["x"] (scan d (pat "x" "loop" "x")),
    bag ["x","z"] (bgp d [xy, yz]), bag ["x","z"] (optional direct second),
    bag ["x","y"] (minus direct second), bag ["x","y"] correlated,
    bag ["x"] (select (union direct second) ["x"] true),
    bag ["x","y"] (scan overlay (pat "x" "t" "y")),
    if groups.isEmpty then "-" else String.intercalate "," groups.mergeSort,
    ← checks restored]

def vectors :=
  String.join ((List.range 64).map fun i => (scenario i).getD "ERROR" ++ "\n")

-- Filters and an invalid head must be decided on actual satisfying bindings.
private def bad : Rule := ⟨"reverse", ruleAtom "y" "r" "x", [ruleAtom "x" "p" "y"], []⟩
private def literal : Quad := ⟨none, ⟨.iri "urn:a", "urn:p", .literal (plain "b")⟩⟩
#guard Datalog.build [literal] [bad] == none
#guard Datalog.build [] [bad] == some []
#guard Datalog.build [literal] [{bad with filters := [("y", .resource)]}] == some [literal]
#guard Datalog.build [] [{bad with head := ruleAtom "unbound" "p" "x"}] == none
#guard Datalog.build [] [bad, bad] == none
#guard (Datalog.build [edge "a" "p" "b", edge "c" "p" "a"] rules).any fun facts =>
  facts.contains (edge "c" "r" "b") && !(facts.contains (edge "a" "r" "a"))
#guard (scenario 0) == some "0\t-\t-\t-\t-\t-\ta_,a_,b_\t-\t-\t-\t0001000"

private def failureRow : Algebra.Row :=
  [("failure", .literal (.typed "1" "http://www.w3.org/2001/XMLSchema#boolean"))]
private def base : Validation.Violation := ⟨node "s", node "x", node "c", none, none, ""⟩
private def shapeJob : Validation.Job :=
  ⟨node "s", [.node (node "x"), .node (node "x")], fun _ _ => some [base,base]⟩
#guard Validation.validator true (.ask false) == some false
#guard Validation.validator true (.select []) == none
#guard Validation.validator false (.select []) == some true
#guard Validation.validator false (.select [[],failureRow]) == none
#guard Validation.direct base [[],failureRow] == none
#guard Validation.direct base [[],[]] == some [base]
#guard Validation.report [] [shapeJob] none ==
  some ⟨[(node "s", [node "x"])], [base]⟩
#guard (Validation.report [] [shapeJob, {shapeJob with visit := fun _ _ => none}] none).isNone
#guard Validation.lengthRange 2 (some 2) [] (.literal (plain "é字")) == some true
#guard Validation.languageIn ["EN"] [] (.literal (tagged "word" "en-GB")) == some true
#guard Validation.uniqueLang [] (node "x") [.literal (tagged "a" "en"), .literal (tagged "b" "EN")] ==
  some false
#guard Validation.bound (fun _ _ => none) false true (node "a") [] (node "b") == some false

private def cursor := Term.resource (.blank "A" "l")
private def listNode (p : String) (o : Term) : Quad :=
  ⟨none, ⟨.blank "A" "l", rdf ++ p, o⟩⟩
private def axiomRow : Quad := ⟨none, ⟨.iri "urn:q", owl ++ "propertyChainAxiom", cursor⟩⟩
#guard (Profiles.paths [axiomRow, listNode "first" (node "p"), listNode "rest" cursor]).isNone
#guard (Profiles.paths [{axiomRow with graph := some (.iri "urn:g")}]).isNone
#guard (Profiles.paths [axiomRow, listNode "first" (node "p"),
  listNode "rest" (.resource (.iri (rdf ++ "nil")))]).any fun rs => rs.length == 1

-- Keep the active domain small since the reference enumerates all
-- assignments. This seed separates RDFS domain from the inverse profile.
private def input : List Quad :=
  [edge "a" "p" "b",
   ⟨none, ⟨.iri "urn:p", rdfs ++ "domain", node "C"⟩⟩,
   ⟨none, ⟨.iri "urn:p", owl ++ "inverseOf", node "q"⟩⟩]

private def inferred (p : Profile) : String := Id.run do
  let some facts := Profiles.compile input p [] | return "ERROR"
  let keys := (quads input facts .inferred).map fun q => match q with
    | ⟨none, ⟨.iri s, pred, .resource (.iri o)⟩⟩ => s ++ " " ++ pred ++ " " ++ o
    | _ => "ERROR"
  return if keys.isEmpty then "-" else String.intercalate "," keys.mergeSort

def profiles : String :=
  String.join <| [("no-rules-v1", Profile.off), ("datalog-v1", Profile.datalog),
    ("rdfs-supported-v1", Profile.supported), ("rdfs-property-chain-v1", Profile.extended)].map
    fun (name, p) => name ++ "\t" ++ inferred p ++ "\n"

end RDF.KernelVectors
