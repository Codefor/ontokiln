import examples.ScenarioReader

open Lean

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
