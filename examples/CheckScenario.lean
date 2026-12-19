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
def row (ask : Bool) (j : Json) : Read Row := do
  if ask then
    unless ← j.getBool? do throw "ASK supports only the true row"
  else
    let _ ← j.getObj?
  return j.compress

def bag (ask : Bool) (j : Json) : Read (List Row) := do
  if ask then return if ← j.getBool? then ["true"] else []
  (← j.getArr?).toList.mapM (row false)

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
    let rows ← bag vars.isNone payload
    total := total + rows.length
    if total > 64 then throw "more than 64 rows"
    result := (w, rows) :: result
  return result.reverse

def claim (ask : Bool) (j : Json) : Read Claim := do
  let text ← (← j.getObjVal? "status").getStr?
  unless text == "certain" || text == "possible" do throw "invalid status"
  let pairs ← (← j.getObjVal? "witnesses").getObj?
  let evidence ← pairs.toList.mapM fun (k, pair) => do
    let [i, n] := (← pair.getArr?).toList | throw "expected a pair of indices"
    pure (⟨k, ← i.getNat?, ← n.getNat?⟩ : Witness)
  return ⟨← row ask (← j.getObjVal? "row"), ← (← j.getObjVal? "min").getNat?,
    ← (← j.getObjVal? "max").getNat?, text == "certain", evidence⟩

def report (vars : Option (List String)) (j : Json) : Read Report := do
  unless (← (← j.getObjVal? "format").getStr?) == "ontokiln-scenario/v1" do
    throw "unknown scenario format"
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
    ← rows.toList.mapM (claim vars.isNone), ← strings (← summary.getObjVal? "unknown"),
    ← strings (← summary.getObjVal? "affects_results"), verdict⟩

def run (request output : Json) (key : Option Json) : Read Bool := do
  let inputs ← axes request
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

def main (args : List String) : IO UInt32 := do
  let [req, key, out] := args | do
    IO.eprintln "usage: ontokiln-check-scenario REQUEST.json (EXPECTED.json|--summary) REPORT.json"
    return 2
  let request ← IO.FS.readFile req
  let expected ← if key == "--summary" then pure none else some <$> IO.FS.readFile key
  let output ← IO.FS.readFile out
  let verdict : Except String Bool := do
    ScenarioCLI.run (← Json.parse request) (← Json.parse output) (← expected.mapM Json.parse)
  match verdict with
  | .ok true =>
    IO.println (if expected.isNone then "summary-consistent" else "accepted")
    return 0
  | .ok false => IO.println "invalid"; return 1
  | .error message => IO.eprintln message; return 2
