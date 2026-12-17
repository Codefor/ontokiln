import Lean.Data.Json
import examples.Derivation

/- Offline adapter. The caller supplies the SHA-256 of the exact trusted
context bytes. examples/replay/check.py pins those bytes before invoking us.
Only the typed checker is covered by the soundness theorem. -/
open RDF RDF.Datalog RDF.Replay Lean

namespace ReplayCLI

private abbrev Read := Except Verdict

private def field (j : Json) (k : String) : Read Json :=
  (j.getObjVal? k).mapError fun _ => .invalid

private def objectSize (j : Json) (n : Nat) : Read Unit := do
  let obj ← j.getObj?.mapError fun _ => Verdict.invalid
  unless obj.size == n do throw .unsupported

private def array (j : Json) : Read (List Json) := do
  let xs ← j.getArr?.mapError fun _ => Verdict.invalid
  if xs.size > 256 then throw .exhausted
  return xs.toList

private def text (j : Json) : Read String := do
  let s ← j.getStr?.mapError fun _ => Verdict.unsupported
  if s.isEmpty then throw .invalid
  return s

-- Small demonstration vocabulary, with no relative IRI resolution.
private def iri (j : Json) : Read String := do
  let s ← text j
  unless s.startsWith "urn:" && s.length > 4 &&
      (s.drop 4).toString.toList.all (fun c => c.isAlphanum || "-._:".toList.contains c) do
    throw .unsupported
  return s

private def graph : Json → Read (Option Resource)
  | .null => .ok none
  | j => do return some (.iri (← iri j))

private def quad (j : Json) : Read Quad := do
  let [g,s,p,o] ← array j | throw .invalid
  return ⟨← graph g, .mk (.iri (← iri s)) (← iri p) (.resource (.iri (← iri o)))⟩

private def context (j : Json) (digest : String) : Read Context := do
  objectSize j 4
  unless (← text (← field j "profile")) == "transitive-iri-v1" do throw .unsupported
  let g ← graph (← field j "graph")
  let p ← iri (← field j "predicate")
  let atom (x y : String) : Atom :=
    ⟨.fixed (g.map Term.resource), .var x, .fixed (some (.resource (.iri p))), .var y⟩
  let rule : Rule := ⟨"transitive", atom "x" "z", [atom "x" "y", atom "y" "z"], []⟩
  let entries ← array (← field j "sources")
  let sources ← entries.mapM fun row => do
    let [doc,q] ← array row | throw Verdict.invalid
    return (← text doc, ← quad q)
  return ⟨digest,sources,[rule]⟩

private def step (j : Json) : Read Step := do
  let q ← quad (← field j "fact")
  if let .ok doc := j.getObjVal? "document" then
    objectSize j 2
    return .leaf (← text doc) q
  objectSize j 4
  let rule ← text (← field j "rule")
  let refs ← (← array (← field j "refs")).mapM fun x => x.getNat?.mapError fun _ => Verdict.invalid
  let bindings ← (← array (← field j "bindings")).mapM fun row => do
    let [name,value] ← array row | throw Verdict.invalid
    return (← text name, some (Term.resource (.iri (← iri value))))
  return .derive rule refs bindings q

private def replay (ctx goal proof : Json) (digest : String) (limit : Nat) : Read Verdict := do
  let trusted ← context ctx digest
  let target ← quad goal
  objectSize proof 2
  let claimed ← text (← field proof "sha256")
  let steps ← array (← field proof "steps")
  if steps.length > limit then throw .exhausted
  return check trusted target ⟨claimed, ← steps.mapM step⟩ limit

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
