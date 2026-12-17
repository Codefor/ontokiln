import Lean.Data.Json
import examples.Derivation
import examples.Derivation.Profiles

/- Offline adapter. The caller supplies the SHA-256 of the exact trusted
context bytes. examples/replay/check.py pins those bytes before invoking us.
Only the typed checker is covered by the soundness theorem. -/
open RDF RDF.Datalog RDF.Replay Lean

namespace ReplayCLI

private abbrev Read := Except Verdict

private def field (j : Json) (k : String) : Read Json :=
  (j.getObjVal? k).mapError fun _ => .invalid

private def objectSize (j : Json) (n : Nat) (wrongSize : Verdict := .unsupported) : Read Unit := do
  let obj ← j.getObj?.mapError fun _ => Verdict.invalid
  unless obj.size == n do throw wrongSize

private def array (j : Json) : Read (List Json) := do
  let xs ← j.getArr?.mapError fun _ => Verdict.invalid
  if xs.size > 256 then throw .exhausted
  return xs.toList

private def string (j : Json) : Read String :=
  j.getStr?.mapError fun _ => Verdict.invalid

private def text (j : Json) : Read String := do
  let s ← j.getStr?.mapError fun _ => Verdict.unsupported
  if s.isEmpty then throw .invalid
  return s

-- Small demonstration vocabulary, with no relative IRI resolution.
private def iri (j : Json) (standard := false) (graphName := false) : Read String := do
  -- Keep the original transitive adapter's error classes. For the new
  -- profiles, malformed fields are invalid and out-of-scope IRIs unsupported.
  let s ← if standard then string j else text j
  if standard && !graphName && vocabulary.contains s then return s
  unless s.startsWith "urn:" && s.length > 4 &&
      (s.drop 4).toString.toList.all (fun c => c.isAlphanum || "-._:".toList.contains c) do
    throw .unsupported
  return s

private def graph (standard : Bool) : Json → Read (Option Resource)
  | .null => .ok none
  | j => do return some (.iri (← iri j standard (graphName := true)))

private def quad (standard : Bool) (j : Json) : Read Quad := do
  let [g,s,p,o] ← array j | throw .invalid
  return ⟨← graph standard g, .mk (.iri (← iri s standard)) (← iri p standard)
    (.resource (.iri (← iri o standard)))⟩

private def cell (j : Json) : Read Cell := do
  let s ← string j
  if s.startsWith "?" then
    -- Datalog.valid checks variable names, range restriction and unique rule IDs.
    return .var (s.drop 1).toString
  return .fixed (some (.resource (.iri (← iri j true))))

private def customRule (g : Option Resource) (j : Json) : Read Rule := do
  objectSize j 3 .invalid
  let id ← string (← field j "id")
  unless id.toList.all (fun c => c.isAlphanum || "_.-".toList.contains c) do
    throw .unsupported
  let atom (row : Json) : Read Atom := do
    let [s,p,o] ← array row | throw .invalid
    return ⟨.fixed (g.map Term.resource), ← cell s, ← cell p, ← cell o⟩
  let head ← atom (← field j "head")
  let body ← array (← field j "body")
  unless body.length == 1 || body.length == 2 do throw .unsupported
  return ⟨id, head, ← body.mapM atom, []⟩

private def rules (profile : String) (g : Option Resource) (j : Json) : Read (List Rule) := do
  match profile with
  | "transitive-iri-v1" =>
    let p ← iri (← field j "predicate")
    let atom (x y : String) : Atom :=
      ⟨.fixed (g.map Term.resource), .var x, .fixed (some (.resource (.iri p))), .var y⟩
    return [⟨"transitive", atom "x" "z", [atom "x" "y", atom "y" "z"], []⟩]
  | "rdfs-supported-v1" | "datalog-iri-v1" =>
    let rdfs := profile == "rdfs-supported-v1"
    if rdfs && g.isSome then throw .unsupported
    let rows ← array (← field j "rules")
    if rows.length > 16 || (!rdfs && rows.isEmpty) then throw .unsupported
    return (if rdfs then rdfsRules else []) ++ (← rows.mapM (customRule g))
  | _ => throw .unsupported

private def context (j : Json) (digest : String) : Read (Context × Bool) := do
  let profile ← text (← field j "profile")
  let standard := profile != "transitive-iri-v1"
  objectSize j 4 (if standard then .invalid else .unsupported)
  let rs ← rules profile (← graph standard (← field j "graph")) j
  let entries ← array (← field j "sources")
  let sources ← entries.mapM fun row => do
    let [doc,q] ← array row | throw Verdict.invalid
    return (← text doc, ← quad standard q)
  return (⟨digest,sources,rs⟩, standard)

private def step (standard : Bool) (j : Json) : Read Step := do
  let q ← quad standard (← field j "fact")
  if let .ok doc := j.getObjVal? "document" then
    objectSize j 2
    return .leaf (← text doc) q
  objectSize j 4
  let rule ← text (← field j "rule")
  let refs ← (← array (← field j "refs")).mapM fun x => x.getNat?.mapError fun _ => Verdict.invalid
  let bindings ← (← array (← field j "bindings")).mapM fun row => do
    let [name,value] ← array row | throw Verdict.invalid
    return (← text name, some (Term.resource (.iri (← iri value standard))))
  return .derive rule refs bindings q

private def replay (ctx goal proof : Json) (digest : String) (limit : Nat) : Read Verdict := do
  let (trusted,standard) ← context ctx digest
  let target ← quad standard goal
  objectSize proof 2
  let claimed ← text (← field proof "sha256")
  let steps ← array (← field proof "steps")
  if steps.length > limit then throw .exhausted
  return check trusted target ⟨claimed, ← steps.mapM (step standard)⟩ limit

private def load (path : String) : ExceptT Verdict IO Json := do
  let bytes ← liftM (IO.FS.withFile path .read (fun h => h.read 65537) : IO ByteArray)
  if bytes.size > 65536 then throw .exhausted
  let some input := String.fromUTF8? bytes | throw .invalid
  let .ok j := Json.parse input | throw .invalid
  return j

def run (args : List String) : ExceptT Verdict IO Verdict := do
  let [ctx,goal,proof,digest,budget] := args | throw .invalid
  unless digest.length == 64 && digest.toList.all
      (fun c => c.isDigit || "abcdef".toList.contains c) do throw .invalid
  let some limit := budget.toNat? | throw .invalid
  if limit > 256 then throw .exhausted
  match replay (← load ctx) (← load goal) (← load proof) digest limit with
  | .ok verdict => return verdict
  | .error e => throw e

end ReplayCLI

def main (args : List String) : IO UInt32 := do
  let args := if args.length == 4 then args ++ ["64"] else args
  let result ← try (ReplayCLI.run args).run catch _ => pure (.error .invalid)
  let verdict := match result with | .ok v | .error v => v
  let (status,code) : String × UInt32 := match verdict with
    | .accepted => ("accepted",0)
    | .invalid => ("invalid",1)
    | .unsupported => ("unsupported",2)
    | .exhausted => ("exhausted",3)
  IO.println status
  return code
