import tests.KernelVectors
import crates.compiler.src.v4_materialize.Datalog
import crates.pack.src.v4.RdfWire
import src.engine.RdfAnswers

/-! Reproducible observations for tests/v4_rdf_reference.rs. The small
alphabet encodes ground RDF terms, never Pack-local ordinals. -/
namespace RDF.Vectors
open Answers

private def uri (name : String) : Resource := .iri ("urn:" ++ name)
private def node (name : String) : Term := .resource (uri name)
private def subjects : Resource := uri "s"
private def named := some (uri "g")
private def fact (graph : Option Resource) (p o : String) : Quad :=
  ⟨graph, ⟨subjects, "urn:" ++ p, node o⟩⟩

private def program : List Datalog.Rule :=
  let a := fun (g : Option Resource) (p : String) =>
    Datalog.Atom.mk (.fixed (g.map Term.resource)) (.fixed (some (.resource subjects)))
      (.fixed (some (node p))) (.var "x")
  let d := a none
  let g := a named
  [⟨"cycle", g "q", [g "r"], []⟩,
   ⟨"forward", g "r", [g "q"], []⟩,
   ⟨"copy", g "q", [d "r"], []⟩,
   ⟨"join", d "r", [d "q", g "p"], []⟩,
   ⟨"seed", d "q", [d "p"], []⟩]

private def closure (seed : List Quad) :=
  (Datalog.build seed program).getD []

private def seeds := [fact none "p" "a", fact none "p" "b", fact named "p" "a",
  fact named "p" "b", fact none "q" "a", fact named "q" "a"]

private def tripleCode (t : Triple) : String :=
  match t.subject, t.object with
  | .iri "urn:s", .resource (.iri o) => (t.predicate.drop 4).toString ++ (o.drop 4).toString
  | _, _ => "?"

private def code (q : Quad) : String :=
  (if q.graph = none then "D" else "G") ++ tripleCode q.triple

private def cell (xs : List String) :=
  if xs.isEmpty then "-" else String.intercalate "," (xs.mergeSort)

private def bit (b : Bool) := if b then "1" else "0"

private def observation (seed closed : List Quad) (v : View) : List String :=
  let graph := unionGraph seed closed v
  let bag := project graph "urn:q"
  [cell ((quads seed closed v).map code), cell (graph.map tripleCode),
   toString bag.length, toString (distinct bag).length]

private def seedFor (mask : Nat) :=
  seeds.zipIdx.filterMap (fun (q, i) => if mask.testBit i then some q else none)

private def occurrences (seed : List Quad) :=
  seed.map (fun q => ("A", q)) ++ seed.map (fun q => ("A", q)) ++
    (seed.filter (fun q => q.triple.object == node "a")).map (fun q => ("B", q))

/-- Compare all data sections plus the first four counts byte for byte.
JSON is outside this fixture. Its length and digest are tested separately. -/
def wires : String :=
  String.join <| [0, 1, 3, 13, 43, 63].map fun mask =>
    let seed := seedFor mask
    let rows := Image.snapshot (occurrences seed) (closure seed)
    let objects := seed.map (fun q => q.triple.object)
    let dict := (["a","b"].map node).filter objects.contains ++ ["g","p","q","r","s"].map node
    let spelling := fun t => match t with
      | Term.resource (.iri x) => "<" ++ x ++ ">"
      | _ => "?"
    let bytes := Wire.body spelling ⟨dict, ["A","B"]⟩ rows []
    toString mask ++ "\t" ++ String.intercalate "," (bytes.map toString) ++ "\n"

private def scenario (mask : Nat) : String :=
  let seed := seedFor mask
  let docs := occurrences seed
  let closed := closure seed
  let provenance := cell (closed.map (fun q =>
    code q ++ ":" ++ String.join ((sources docs q).mergeSort)))
  String.intercalate "\t" <| ["graph", toString mask, provenance] ++
    [View.asserted, .inferred, .closure].flatMap (observation seed closed) ++
    [bit (conforms (unionGraph seed closed .closure) subjects "urn:q" 2)]

private def roles : String :=
  let terms := [node "i", .resource (.blank "A" "n"), .literal (plain "x"),
    .triple (uri "s") "urn:p" (node "o")]
  String.join <| (none :: terms.map some).flatMap fun g =>
    terms.flatMap fun s => terms.flatMap fun p =>
      terms.map fun o => bit (check ⟨g, s, p, o⟩).isSome

/-- Left and right Turtle forms plus independently constructed abstract terms.
'split' uses two documents. Otherwise both terms are parsed in one document. -/
private def pair (split : Bool) (a b : String) (x y : Term) :=
  String.intercalate "\t" ["pair", bit split, a, b, bit (decide (x = y))]

private def terms : List String :=
  let int := "http://www.w3.org/2001/XMLSchema#integer"
  let text := "http://www.w3.org/2001/XMLSchema#string"
  let blank := fun doc => Term.resource (.blank doc "n")
  let nested := fun doc => Term.triple (uri "s") "urn:p" (.triple (uri "s") "urn:q" (blank doc))
  let quote := "<<( <urn:s> <urn:p> <<( <urn:s> <urn:q> _:n )>> )>>"
  [pair false "\"x\"" ("\"x\"^^<" ++ text ++ ">") (.literal (plain "x")) (.literal (.typed "x" text)),
   pair false "\"x\"@EN-gb" "\"x\"@en-GB" (.literal (tagged "x" "EN-gb")) (.literal (tagged "x" "en-GB")),
   pair false "\"x\"@en" "\"x\"@fr" (.literal (tagged "x" "en")) (.literal (tagged "x" "fr")),
   pair false "\"x\"@ar--ltr" "\"x\"@ar--rtl" (.literal (tagged "x" "ar" (some .ltr)))
     (.literal (tagged "x" "ar" (some .rtl))),
   pair false ("\"01\"^^<" ++ int ++ ">") ("\"1\"^^<" ++ int ++ ">")
     (.literal (.typed "01" int)) (.literal (.typed "1" int)),
   pair false "\"1\"" ("\"1\"^^<" ++ int ++ ">") (.literal (plain "1")) (.literal (.typed "1" int)),
   pair true "<urn:%41>" "<urn:A>" (node "%41") (node "A"),
   pair true "<urn:x>" "\"urn:x\"" (node "x") (.literal (plain "urn:x")),
   pair true "<urn:x>" "<urn:x>" (node "x") (node "x"),
   pair false "_:n" "_:n" (blank "A") (blank "A"),
   pair true "_:n" "_:n" (blank "A") (blank "B"),
   pair false quote quote (nested "A") (nested "A"),
   pair true quote quote (nested "A") (nested "B")]

def vectors : String :=
  String.intercalate "\n" (["roles\t" ++ roles] ++ terms ++ (List.range 64).map scenario) ++ "\n"

-- Hand expectations catch an empty oracle, self-supporting cycles,
-- accidental union-as-rule-input, and early bag deduplication.
#guard Datalog.build [] program == some []
#guard closure [fact named "p" "a"] == [fact named "p" "a"]
#guard (closure [fact none "p" "a", fact named "p" "a"]).length == 6
#guard observation seeds [] .asserted == ["Dpa,Dpb,Dqa,Gpa,Gpb,Gqa", "pa,pb,qa", "1", "1"]
#guard observation seeds (closure seeds) .closure ==
  ["Dpa,Dpb,Dqa,Dqb,Dra,Drb,Gpa,Gpb,Gqa,Gqb,Gra,Grb", "pa,pb,qa,qb,ra,rb", "2", "1"]

end RDF.Vectors

def main (args : List String) : IO Unit :=
  IO.print (match args with
    | ["profiles"] => RDF.KernelVectors.profiles
    | ["wire"] => RDF.Vectors.wires
    | ["kernel"] => RDF.KernelVectors.vectors
    | _ => RDF.Vectors.vectors)
