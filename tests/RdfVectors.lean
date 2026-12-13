import crates.compiler.src.v4_materialize.RdfRules
import src.engine.RdfAnswers

/-! Reproducible observations for tests/v4_rdf_reference.rs. The small
alphabet encodes ground RDF terms, never Pack-local ordinals. -/
namespace RDF.Vectors
open Rules Answers

private def uri (name : String) : Resource := .iri ("urn:" ++ name)
private def node (name : String) : Term := .resource (uri name)
private def subjects : Resource := uri "s"
private def named := some (uri "g")
private def fact (graph : Option Resource) (p o : String) : Quad :=
  ⟨graph, ⟨subjects, "urn:" ++ p, node o⟩⟩

private def ground (x : String) : List Clause :=
  let d := fact none
  let g := fact named
  [⟨[g "r" x], g "q" x⟩,
   ⟨[g "q" x], g "r" x⟩,
   ⟨[d "r" x], g "q" x⟩,
   ⟨[d "q" x, g "p" x], d "r" x⟩,
   ⟨[d "p" x], d "q" x⟩]

private def seeds := [fact none "p" "a", fact none "p" "b", fact named "p" "a",
  fact named "p" "b", fact none "q" "a", fact named "q" "a"]

private def program := ground "a" ++ ground "b"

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

private def scenario (mask : Nat) : String :=
  let seed := seeds.zipIdx.filterMap (fun (q, i) => if mask.testBit i then some q else none)
  let docs := seed.map (fun q => ("A", q)) ++ seed.map (fun q => ("A", q)) ++
    (seed.filter (fun q => q.triple.object == node "a")).map (fun q => ("B", q))
  let closed := evaluate seed program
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
#guard evaluate [] program == []
#guard evaluate [fact named "p" "a"] program == [fact named "p" "a"]
#guard (evaluate [fact none "p" "a", fact named "p" "a"] program).length == 6
#guard observation seeds [] .asserted == ["Dpa,Dpb,Dqa,Gpa,Gpb,Gqa", "pa,pb,qa", "1", "1"]
#guard observation seeds (evaluate seeds program) .closure ==
  ["Dpa,Dpb,Dqa,Dqb,Dra,Drb,Gpa,Gpb,Gqa,Gqb,Gra,Grb", "pa,pb,qa,qb,ra,rb", "2", "1"]

end RDF.Vectors

def main : IO Unit := IO.print RDF.Vectors.vectors
