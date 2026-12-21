import Lean.Data.Json
import src.engine.ProductCases
import examples.ScenarioReader

/-!
Differential test driver for the two public inputs in ProductCases.lean.
Input is the SDK's observation log. No invocation of the production engine
or the producer's diff algorithm is used to generate the expected answers.
The JSON adapter and fixture mapping are reviewed and mutation-tested,
not included in the typed proofs.
-/
open Lean RDF RDF.Reference RDF.Product RDF.Product.Sample ProductControl
namespace ApiCheck

abbrev Read := Except String
abbrev obj := Json.mkObj
abbrev get := Json.getObjVal?

def expect (label : String) (actual wanted : Json) : Read Unit := do
  unless actual == wanted do throw s!"{label}: expected {wanted.compress}, got {actual.compress}"

def field (j : Json) (key : String) (wanted : Json) : Read Unit := do
  expect key (← get j key) wanted

def items (j : Json) : Read (List Json) := do return (← j.getArr?).toList

def sameBag (label : String) (actual expected : List Json) : Read Unit := do
  unless decide ((actual.map Json.compress).Perm (expected.map Json.compress)) do
    throw s!"{label}: different multisets"

-- The SDK fixture only uses named nodes. Unsupported terms fail the check.
def resource : Resource → Read String
  | .iri name => return name
  | _ => throw "expected an IRI"

def name : RDF.Term → Read String
  | .resource r => resource r
  | _ => throw "expected an IRI"

def spell (s : String) := "<" ++ s ++ ">"

def encode (q : Quad) : Read Json := do
  let g ← q.graph.mapM resource
  let t := q.triple
  return toJson [toJson (g.map spell), toJson (spell (← resource t.subject)),
    toJson (spell t.predicate), toJson (spell (← name t.object))]

def physical (rows : Engine) : Read (List Json) :=
  rows.mapM fun f => do return toJson [← encode f.quad, toJson f.asserted, toJson f.origins]

def bindings (xs : Algebra.Bag) : Read (List Json) := do
  let names ← xs.mapM fun row => do
    let [("s", term)] := row | throw "unexpected projection"
    name term
  return names.mergeSort.map fun s =>
    obj [("s", obj [("type", .str "uri"), ("value", .str s)])]

def selectJson (xs : List Json) := obj [
  ("head", obj [("vars", toJson ["s"])]), ("results", obj [("bindings", toJson xs)])]

def askJson (b : Bool) := obj [("head", obj []), ("boolean", toJson b)]

def resultJson (r : ProductControl.Result Json) : Read Json := do
  let reply := fun status answer => obj [("status", .str status), ("answer", answer)]
  match r with
  | .complete (.select rows) => return reply "complete" (selectJson rows)
  | .complete (.ask b) => return reply "complete" (askJson b)
  | .truncated rows => return reply "truncated" (selectJson rows)
  | .failed => return reply "failed" .null
  | .stopped .deadline => return reply "timed_out" .null
  | .stopped .cancel => return reply "cancelled" .null
  | .stopped (.work .scan _) => return reply "scan_budget_exceeded" .null
  | .stopped (.work .plan _) => return reply "plan_budget_exceeded" .null
  | .stopped (.work .join _) => return reply "join_budget_exceeded" .null
  | .stopped (.work .path _) => return reply "path_budget_exceeded" .null
  | .stopped (.work .sort _) => return reply "sort_budget_exceeded" .null
  | .stopped (.work .buffer _) => return reply "buffer_budget_exceeded" .null
  | .resultLimit => return reply "result_budget_exceeded" .null

def controls (log : Json) (rows : Engine) : Read Unit := do
  let raw := some (ProductControl.Answer.select (← bindings (plan rows .closure)))
  let expected : List (ProductControl.Result Json) := [
    publish {} [] raw,
    publish {rows := some 1} [] raw,
    publish {rows := some 1, truncate := true} [] raw,
    publish {} [.cancel] raw,
    publish {cap := fun _ => some 0} [.work .scan 1] raw,
    publish {} [.deadline] raw,
    publish {} [] none,
    publish {rows := some 0} [] (some (.ask true))]
  let work : List Kind := [.plan, .join, .path, .sort, .buffer]
  let stops := work.map fun k =>
    publish {cap := fun _ => some 0, truncate := true} [.work k 1] raw
  field log "controls" (toJson (← (expected ++ stops).mapM resultJson))

def views : List (String × View) := [("asserted", .asserted), ("inferred", .inferred), ("closure", .closure)]

def violation := obj [("focus_node", .str "urn:a"), ("focus_term", .str "<urn:a>"),
    ("message", .str "MinCount(2) not satisfied"), ("path", .str "<urn:linked>"),
    ("shape_ref", .str "urn:shape"), ("source_shape", .str "urn:shape"),
    ("source_constraint_component", .str "http://www.w3.org/ns/shacl#MinCountConstraintComponent")]

def violations (rows : Engine) : Read (List Json) := do
  let some ok := valid rows | throw "failed reference SHACL job"
  return if ok then [] else [violation]

def validation (j : Json) (rows : Engine) (diagnostic : Bool) : Read Unit := do
  let expected ← violations rows
  field j "checked_shapes" (toJson 1)
  field j "conforms" (toJson expected.isEmpty)
  field j "violations" (toJson expected.length)
  let report ← get j "report"
  field report "conforms" (toJson expected.isEmpty)
  field report "target_count" (toJson 1)
  field report "coverage" (toJson [obj [("focus_nodes", toJson ["<urn:a>"]),
    ("shape", .str "urn:shape"), ("target_count", toJson 1)]])
  if diagnostic && !expected.isEmpty then
    let doc ← get (← get (← get report "provenance") "documents") "shapes:0"
    field doc "document_id" (.str "constraints")
  let evidence := obj [("shape_documents", toJson ["shapes:0"]), ("constraint_documents", toJson ([] : List String)),
    ("data", obj [("status", .str "no_value"), ("quads", toJson ([] : List String))])]
  field report "violations" (toJson (if diagnostic then
    expected.map fun v => v.setObjVal! "provenance" evidence else expected))

def observe (j : Json) (rows : Engine) : Read Unit := do
  sameBag "physical" (← items (← get j "physical")) (← physical rows)
  let answers ← views.mapM fun (_, v) => do return selectJson (← bindings (plan rows v))
  field j "answers" (toJson answers)
  let projected ← bindings (bound rows)
  field j "bound" (selectJson projected)
  field j "lateral" (selectJson projected)
  let some tableRows := withTable rows | throw "bad reference table"
  field j "with_table" (selectJson (← bindings tableRows))
  field j "named" (selectJson (← bindings (fromGraph rows)))
  field j "bad_table" (.bool false)
  field j "missing_parameter" (.bool false)
  field j "bound_controlled" (← resultJson (.complete (.select projected)))
  let some answer := staged rows | throw "reference overlay failed"
  field j "staged" (askJson answer)
  field j "chain" (← resultJson (.complete (.ask answer)))
  let some [asset] := Derived.asset staging (Algebra.data (seed rows) (allFacts rows) .closure)
    | throw "expected exactly one projected fact"
  let subject ← resource asset.subject
  field j "asset" (.str (spell subject ++ " " ++ spell asset.predicate ++ " " ++
    spell (← name asset.object) ++ " .\n"))
  field j "after" (askJson (Algebra.ask (query rows .closure askTemp)))
  let embedded ← get j "embedded"
  field embedded "checked_shapes" (toJson 0)
  field embedded "conforms" (.bool true)
  field embedded "violations" (toJson 0)
  validation (← get j "validation") rows false
  validation (← get j "diagnostic") rows true

def direction (j : Json) : Read (ProductDiff.Direction String) := do
  return ⟨← (← get j "count").getNat?, (← items (← get j "samples")).map Json.compress⟩

def delta (label : String) (j : Json) (xs ys : List Json) : Read Unit := do
  let left := xs.map Json.compress
  let right := ys.map Json.compress
  unless ProductDiff.checkDirection left right 1 (← direction (← get j "removed")) &&
      ProductDiff.checkDirection right left 1 (← direction (← get j "added")) do
    throw s!"{label}: wrong delta or samples"

def compare (j : Json) (old new : Engine) (files : Bool)
    (leftMeta rightMeta shapeDigest : Json) : Read Unit := do
  for (side, metadata, n) in [("before", leftMeta, old.length), ("after", rightMeta, new.length)] do
    let snapshot ← get j side
    field snapshot "profile" (← get metadata "profile_id")
    field snapshot "quads" (toJson n)
    for key in ["source_tree_digest", "semantic_fingerprint"] do
      field snapshot key (← get metadata key)
  let beforeDocs ← items (← get leftMeta "documents")
  let afterDocs ← items (← get rightMeta "documents")
  field j "format" (.str "ontokiln-pack-diff/v1")
  field j "samples_per_direction" (toJson 1)
  let [q] ← items (← get j "queries") | throw "expected one comparison"
  if files then
    unless (← (← get q "path").getStr?).endsWith "/linked.rq" do throw "wrong frozen query"
  else field q "path" (.str "linked")
  delta "documents" (← get j "documents") beforeDocs afterDocs
  for (label, v) in views do
    let facts := fun rows => (quads (seed rows) (allFacts rows) v).mapM encode
    delta label (← get (← get j "facts") label) (← facts old) (← facts new)
    let left ← bindings (plan old v)
    let right ← bindings (plan new v)
    let result ← get q label
    field result "vars" (toJson ["s"])
    field result "before" (toJson left.length)
    field result "after" (toJson right.length)
    let changes ← get result "rows"
    let d : ProductDiff.Delta String := ⟨← direction (← get changes "removed"),
      ← direction (← get changes "added"), ← (← get result "sequence_changed").getBool?⟩
    let observed := fun (xs : List Json) => ProductAnalysis.selectRows
      ({raw := some (.select (xs.map Json.compress))} : ProductAnalysis.Read String)
    unless ProductDiff.accept (observed left) (observed right) 1 d do
      throw s!"{label}: wrong query comparison"
  let rules ← get j "rules"
  field rules "sequence_changed" (.bool false)
  delta "rules" (← get rules "user_rules") [] []
  let shacl ← get j "shacl"
  let beforeErrors ← violations old
  let afterErrors ← violations new
  for (side, errors) in [("before", beforeErrors), ("after", afterErrors)] do
    let result ← get shacl side
    field result "conforms" (toJson errors.isEmpty)
    field result "violations" (toJson errors.length)
    field result "targets" (toJson 1)
    field result "embedded" (.bool false)
    field result "shape_sha256" (toJson [shapeDigest])
  delta "shacl" (← get shacl "violations") beforeErrors afterErrors

def projection (j : Json) : Read Unit := do
  let names ← (← items (← get j "terms")).mapM fun t => do
    field t "kind" (.str "named_node")
    (← get t "value").getStr?
  let subjects ← (← items (← get j "selected_subjects")).mapM fun index => do
    let some s := names[← index.getNat?]? | throw "bad subject id"
    pure s
  unless subjects == ["urn:a"] do throw "wrong projected subjects"
  field j "direct" (.arr #[])
  let mut actual := []
  for doc in ← items (← get j "documents") do
    field doc "members" (.arr #[])
    let id ← get (← get doc "document") "document_id"
    for triple in ← items (← get doc "metadata") do
      let values ← (← items triple).mapM fun i => do
        let some s := names[← i.getNat?]? | throw "bad metadata id"
        pure s
      actual := toJson [id, toJson values] :: actual
  let selected := typedMetadata before.sources "urn:base" (iri "Wanted")
  let expected ← selected.mapM fun (doc, q) => do
    let t := q.triple
    return toJson [toJson doc, toJson [← resource t.subject, t.predicate, ← name t.object]]
  sameBag "type selection" actual (expected.eraseDups)

-- Check the exact value, every matching physical graph and each document.
-- In this fixture, x is in two graphs and y only in the default graph.
def directEvidence (j metadata : Json) (rows : Engine) : Read Unit := do
  let report ← get j "report"
  field j "checked_shapes" (toJson 1)
  field j "conforms" (.bool false)
  field j "violations" (toJson 2)
  field report "conforms" (.bool false)
  field report "target_count" (toJson 1)
  field report "coverage" (toJson [obj [("focus_nodes", toJson ["<urn:a>"]),
    ("shape", .str "urn:probe"), ("target_count", toJson 1)]])
  let provenance ← get report "provenance"
  let table ← get provenance "documents"
  for key in ["source_tree_digest", "semantic_fingerprint"] do
    field provenance key (← get metadata key)
  let [a, b] ← items (← get metadata "documents") | throw "missing documents"
  field table "pack:0" a
  field table "pack:1" b
  field (← get table "shapes:0") "document_id" (.str "sources-shape")
  let errors ← items (← get report "violations")
  let terms ← errors.mapM fun e => get e "value_term"
  sameBag "reported values" terms [toJson "<urn:x>", toJson "<urn:y>"]
  for e in errors do
    field e "focus_term" (.str "<urn:a>")
    field e "path" (.str "<urn:base>")
    field e "source_shape" (.str "urn:probe")
    let ev ← get e "provenance"
    field ev "shape_documents" (toJson ["shapes:0"])
    let data ← get ev "data"
    field data "status" (.str "matched")
    let t := (fact "a" "base" (if (← get e "value_term") == toJson "<urn:x>" then "x" else "y")).triple
    let expected ← (rows.filter fun x => x.quad.triple == t).mapM fun f => do
      let graph ← f.quad.graph.mapM resource
      let docs ← f.origins.mapM fun id => do
        match id with
        | "data" => pure "pack:0"
        | "other" => pure "pack:1"
        | _ => throw "unknown document"
      return obj [("graph_term", toJson (graph.map spell)), ("asserted", toJson f.asserted),
        ("documents", toJson docs)]
    sameBag "data provenance" (← items (← get data "quads")) expected

def evidenceCheck (j metadata : Json) : Read Unit := do
  let snapshot ← get j "snapshot"
  for key in ["profile_id", "source_tree_digest", "semantic_fingerprint"] do
    field snapshot key (← get metadata key)
  let [doc, _] ← items (← get metadata "documents") | throw "missing data document"
  let [leaf, rule] ← items (← get j "steps") | throw "expected a two-step proof"
  field leaf "kind" (.str "asserted")
  field leaf "document_id" (.str "data")
  field leaf "sha256" (← get doc "sha256")
  field leaf "fact" (← encode (fact "a" "base" "y"))
  field rule "kind" (.str "apply")
  field rule "rule" (.str "link")
  field rule "refs" (toJson [0])
  field rule "fact" (← encode goal)
  -- Replay compares the ordered substitution in rule slot order.
  field rule "bindings" (toJson [["?s","<urn:a>"], ["?o","<urn:y>"]])

def run (log : Json) : Read Unit := do
  let some old := full before | throw "bad first reference"
  let some new := full after | throw "bad second reference"
  for (key, n, expected) in [("originals", 6, old), ("rebuilt", 4, new)] do
    let reports ← items (← get log key)
    unless reports.length == n do throw s!"missing observation in {key}"
    for j in reports do observe j expected
  let inspect ← get log "inspect"
  let manifest ← get log "manifest"
  field (← get log "schema") "title" (.str "pack-artifact-manifest/v1")
  let files ← get log "files"
  let image ← get files "before"
  field manifest "pack" image
  field manifest "pack_version" (toJson 4)
  field inspect "pack_version" (toJson 4)
  -- The fixture uses only IRIs and all dictionary terms occur in the quads.
  let terms ← old.mapM fun f => do
    let t := f.quad.triple
    return [← resource t.subject, t.predicate, ← name t.object] ++
      (← f.quad.graph.mapM resource).toList
  field inspect "terms" (toJson terms.flatten.eraseDups.length)
  field inspect "quads" (toJson old.length)
  field inspect "metadata" (← get log "before_metadata")
  field inspect "kernel" (← get log "kernel")
  field inspect "pack_sha256" (← get image "sha256")
  field manifest "compiler" (← get log "kernel")
  field manifest "metadata" (← get log "before_metadata")
  field log "last" (← encode goal)
  for key in ["verified", "direct_verified", "recovered", "scenario_verified", "full_verified"] do field log key (.bool true)
  for key in ["stale_digest","overwrite","other_pack","other_target","invalid_projection",
              "stale_recipe","altered_rules","stale_rebuild","truncated_comparison","stale_scenario","zero_depth"] do
    field (← get log "must_reject") key (.bool false)
  projection (← get log "projection")
  controls log old
  let left ← get log "before_metadata"
  let right ← get log "after_metadata"
  for metadata in [left, right] do
    field metadata "profile_id" (.str "datalog-v1")
    field metadata "fixpoint_reached" (.bool true)
    let [a, b] ← items (← get metadata "documents") | throw "wrong document count"
    field a "document_id" (.str "data")
    field b "document_id" (.str "other")
  directEvidence (← get log "source_diagnostic") left old
  let shapeDigest ← get log "shape_digest"
  compare (← get log "diff") old new false left right shapeDigest
  let fromFiles ← get log "file_diff"
  for side in ["before", "after"] do
    field (← get fromFiles side) "pack_sha256" (← get (← get files side) "sha256")
  compare fromFiles old new true left right shapeDigest
  let x := (allFacts old).contains goal
  let y := (allFacts new).contains goal
  field log "ask_diff" (obj [("before", toJson x), ("after", toJson y), ("changed", toJson (x != y))])
  let recipe ← get log "recipe"
  field recipe "format" (.str "ontokiln-recipe/v1")
  field recipe "profile" (← get left "profile_id")
  for key in ["source_tree_digest", "semantic_fingerprint"] do field recipe key (← get left key)
  let [rule] ← items (← get recipe "rules") | throw "wrong recipe"
  field rule "rule_id" (.str "link")
  field rule "body" (toJson [["?s", "<urn:base>", "?o"]])
  field rule "head" (toJson ["?s", "<urn:linked>", "?o"])
  field rule "filters" (.arr #[])
  evidenceCheck (← get log "proof") left
  let [axis] := pair | throw "bad fixture"
  let program := obj [("input_predicate", .str "<urn:input>"), ("derived", .arr #[]),
    ("domains", obj [(axis.name, toJson axis.domain)]),
    ("query", .str "ASK { <urn:key> <urn:input> ?s . ?s <urn:linked> <urn:y> }")]
  field log "request" (obj [("program", program), ("known", obj []), ("facts", .arr #[]),
    ("expect_version", .null), ("trace", .bool false)])
  let scenario ← get log "scenario"
  field scenario "semantic_fingerprint" (← get left "semantic_fingerprint")
  field scenario "view" (.str "closure")
  field scenario "version" (← get log "expected_version")
  field scenario "request_sha256" (← get log "expected_request_digest")
  let report ← ScenarioCLI.report none scenario
  let subjects ← (bound old).mapM fun row => do
    let some t := row.lookup "s" | throw "unbound scenario subject"
    return spell (← name t)
  let answers := axis.domain.map fun x =>
    ([(axis.name, x)], if subjects.contains x then ["true"] else [])
  unless Scenario.certify [axis] true answers report do throw "wrong scenario"
  let run := fun (trace : List Demand) (w : Scenario.World) =>
    completion ((w.lookup axis.name).any subjects.contains) trace
  let budget := fun n f i => {analysisBudget n f i with buffer := none}
  let gate := fun n f i => ProductAnalysis.scenario pair true (run []) (budget n f i) report
  field log "scenario_delivery" (toJson [gate 2 2 2, gate 1 2 2, gate 2 1 2, gate 2 2 1,
    ProductAnalysis.scenario pair true (run [.cancel]) (budget 2 2 2) report])

end ApiCheck

def main (args : List String) : IO UInt32 := do
  let [file] := args | do
    IO.eprintln "usage: ontokiln-check-product SDK-TRACE.json"
    return 2
  let raw ← IO.FS.readFile file
  match Json.parse raw >>= ApiCheck.run with
  | .ok _ => IO.println "accepted"; return 0
  | .error msg => IO.eprintln msg; return 1
