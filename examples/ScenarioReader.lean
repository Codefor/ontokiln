import Lean.Data.Json
import src.scenario.Inputs

/-! Offline adapter for small public cases. Trust the request and the independent
answer key, not the producer's summary. JSON decoding, canonical RDF spellings,
and the association of the key with a particular query are outside the theorem. -/
open Lean Scenario

namespace ScenarioCLI

abbrev Read := Except String

def strings (j : Json) : Read (List String) := do
  (← j.getArr?).toList.mapM Json.getStr?

def assignment (j : Json) : Read World := do
  (← j.getObj?).toList.mapM fun (k, v) => do return (k, ← v.getStr?)

def axes (request : Json) : Read (List Axis) := do
  let domains ← (← (← request.getObjVal? "program").getObjVal? "domains").getObj?
  let fixed ← assignment (((← request.getObj?).get? "known").getD (Json.mkObj []))
  unless domains.size ≤ 8 && fixed.all (fun x => domains.contains x.1) do
    throw "unsupported axes or unknown key"
  let mut size := 1
  let mut result := []
  for (k, v) in domains.toList do
    let values ← strings v
    let known := fixed.lookup k
    unless 0 < values.length && values.length ≤ 64 && decide values.Nodup &&
        known.all values.contains do throw "invalid or unsupported domain"
    size := size * (if known.isSome then 1 else values.length)
    if size > 32 then throw "more than 32 worlds"
    result := (⟨k, values, known⟩ : Axis) :: result
  return result.reverse

-- The full binding is the row identity, including datatype, language and direction.
def cell (j : Json) : Read Unit := do
  let kind ← (← j.getObjVal? "type").getStr?
  let _ ← (← j.getObjVal? "value").getStr?
  unless ["uri", "bnode", "literal"].contains kind do throw "unknown RDF term kind"
  let fields ← j.getObj?
  for (k, v) in fields.toList do
    if k == "type" || k == "value" then continue
    unless kind == "literal" do throw "non-literal annotation"
    let text ← v.getStr?
    match k with
    | "datatype" => if fields.contains "xml:lang" then throw "datatype and language"
    | "xml:lang" => if text.isEmpty then throw "empty language"
    | "its:dir" =>
      unless fields.contains "xml:lang" && ["ltr", "rtl"].contains text do
        throw "invalid literal direction"
    | _ => throw "unknown binding field"

-- An unbound variable may be absent. A binding outside the projection is invalid
-- even when the same bad row appears in the summary and every alternative.
def row (vars : Option (List String)) (j : Json) : Read Row := do
  match vars with
  | none => unless ← j.getBool? do throw "ASK supports only the true row"
  | some names =>
    for (name, value) in (← j.getObj?).toList do
      unless names.contains name do throw "unprojected variable"
      cell value
  return j.compress

def bag (vars : Option (List String)) (j : Json) : Read (List Row) := do
  if vars.isNone then return if ← j.getBool? then ["true"] else []
  (← j.getArr?).toList.mapM (row vars)

-- The trusted key uses null for ASK and an ordered variable list for SELECT.
-- On the producer side also check the answer kind and projected columns.
def answers (vars : Option (List String)) (reference : Bool) (j : Json) : Read Answers := do
  let xs ← j.getArr?
  if xs.size > 32 then throw "too many alternatives"
  let mut result := []
  let mut total := 0
  for x in xs do
    let w ← assignment (← x.getObjVal? "requires")
    let a ← x.getObjVal? "answer"
    let payload ← if reference then pure a else do
      let head ← a.getObjVal? "head"
      let obj ← a.getObj?
      match vars with
      | none =>
        unless (← head.getObj?).isEmpty && !obj.contains "results" do throw "expected ASK"
        a.getObjVal? "boolean"
      | some names =>
        unless !obj.contains "boolean" && (← strings (← head.getObjVal? "vars")) == names do
          throw "wrong SELECT projection"
        (← a.getObjVal? "results").getObjVal? "bindings"
    let rows ← bag vars payload
    total := total + rows.length
    if total > 64 then throw "more than 64 rows"
    result := (w, rows) :: result
  return result.reverse

def claim (vars : Option (List String)) (j : Json) : Read Claim := do
  let text ← (← j.getObjVal? "status").getStr?
  unless text == "certain" || text == "possible" do throw "invalid status"
  let pairs ← (← j.getObjVal? "witnesses").getObj?
  let evidence ← pairs.toList.mapM fun (k, pair) => do
    let [i, n] := (← pair.getArr?).toList | throw "expected a pair of indices"
    pure (⟨k, ← i.getNat?, ← n.getNat?⟩ : Witness)
  return ⟨← row vars (← j.getObjVal? "row"), ← (← j.getObjVal? "min").getNat?,
    ← (← j.getObjVal? "max").getNat?, text == "certain", evidence⟩

def digest (j : Json) : Read String := do
  let text ← j.getStr?
  unless text.length == 64 && text.toList.all (fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')) do
    throw "invalid digest"
  return text

def report (vars : Option (List String)) (j : Json) : Read Report := do
  unless (← (← j.getObjVal? "format").getStr?) == "ontokiln-scenario/v1" do
    throw "unknown scenario format"
  if let some names := vars then
    unless decide names.Nodup && names.all (fun n => !n.isEmpty) do throw "invalid projection"
  for key in ["version", "semantic_fingerprint", "request_sha256"] do
    let _ ← digest (← j.getObjVal? key)
  unless ["asserted", "inferred", "closure"].contains (← (← j.getObjVal? "view").getStr?) do
    throw "unknown view"
  let summary ← j.getObjVal? "summary"
  let verdict ← match (← summary.getObj?).get? "ask" with
    | none => pure none
    | some (.str "certain_true") => pure (some Verdict.always)
    | some (.str "certain_false") => pure (some Verdict.never)
    | some (.str "unknown") => pure (some Verdict.mixed)
    | _ => throw "invalid ASK verdict"
  let rows ← (← summary.getObjVal? "rows").getArr?
  if rows.size > 64 then throw "too many summary rows"
  return ⟨← answers vars false (← j.getObjVal? "alternatives"),
    ← rows.toList.mapM (claim vars), ← strings (← summary.getObjVal? "unknown"),
    ← strings (← summary.getObjVal? "affects_results"), verdict⟩

def run (request output : Json) (key : Option Json) : Read Bool := do
  let inputs ← axes request
  match (← request.getObj?).get? "expect_version" with
  | none | some .null => pure ()
  | some pinned =>
    unless (← digest pinned) == (← digest (← output.getObjVal? "version")) do return false
  let some key := key | do
    let some first := (← (← output.getObjVal? "alternatives").getArr?)[0]? | return false
    let a ← first.getObjVal? "answer"
    let vars ← if (← a.getObj?).contains "boolean" then pure none
      else some <$> strings (← (← a.getObjVal? "head").getObjVal? "vars")
    return checkSummary inputs vars.isNone (← report vars output)
  let vars ← match ← key.getObjVal? "vars" with
    | .null => pure none
    | j => some <$> strings j
  let expected ← answers vars true (← key.getObjVal? "answers")
  return certify inputs vars.isNone expected (← report vars output)

end ScenarioCLI
