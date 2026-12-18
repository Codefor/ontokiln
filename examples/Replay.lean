import Lean.Data.Json
import examples.Derivation.Indexed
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

private structure Inputs where
  rules : List Rule
  sources : Array (String × Quad)
  standard : Bool

private def context (j : Json) (maxSources : Nat) : Read Inputs := do
  let profile ← text (← field j "profile")
  let standard := profile != "transitive-iri-v1"
  objectSize j 4 (if standard then .invalid else .unsupported)
  let rs ← rules profile (← graph standard (← field j "graph")) j
  let entries ← (← field j "sources").getArr?.mapError fun _ => Verdict.invalid
  if entries.size > maxSources then throw .exhausted
  let sources ← entries.mapM fun row => do
    let [doc,q] ← array row | throw Verdict.invalid
    return (← text doc, ← quad standard q)
  return ⟨rs, sources, standard⟩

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

private def certificate (proof : Json) (standard : Bool) (limit : Nat) : Read Certificate := do
  objectSize proof 2
  let claimed ← text (← field proof "sha256")
  let steps ← array (← field proof "steps")
  if steps.length > limit then throw .exhausted
  return ⟨claimed, ← steps.mapM (step standard)⟩

private def load (path : String) (cap : Nat) : ExceptT Verdict IO String := do
  let bytes ← liftM (IO.FS.withFile path .read (fun h => h.read (cap + 1).toUSize) : IO ByteArray)
  if bytes.size > cap then throw .exhausted
  let some input := String.fromUTF8? bytes | throw .invalid
  return input

private def parse (row : String) : Read Json := do
  if row.utf8ByteSize > 65536 then throw .exhausted
  Json.parse row |>.mapError fun _ => .invalid

-- Bound splitting even if a caller supplies a file consisting of newlines.
private def lines (s : String) : Read (List String) := do
  if s.isEmpty then throw .invalid
  let chunks := ((s.split '\n').take 1026).toList
  let rows := if s.endsWith "\n" then chunks.dropLast else chunks
  if rows.length > 1024 then throw .exhausted
  return rows.map (·.toString)

deriving instance Hashable for Resource, Direction, Literal, RDF.Term, Triple, Quad

-- This cache only suggests offsets. checkIndexed retrieves the original
-- source rows and the typed checker verifies every document and quad.
-- Return the map itself. A function-valued result can be eta-expanded,
-- moving construction into every leaf lookup in the compiled checker.
private def index (entries : Array (String × Quad)) : Std.HashMap (String × Quad) Nat := Id.run do
  let mut table : Std.HashMap (String × Quad) Nat := {}
  for h : i in [:entries.size] do
    table := table.insert entries[i] i
  return table

private def batch (trusted : Inputs) (digest : String) (limit : Nat)
    (goals proofs : String) : Read (List Verdict) := do
  let targets ← lines goals
  let candidates ← lines proofs
  let table := index trusted.sources
  let lookup := fun doc q => table[(doc,q)]?
  let one (goal proof : String) : Read Verdict := do
    let target ← quad trusted.standard (← parse goal)
    let cert ← certificate (← parse proof) trusted.standard limit
    return checkIndexed digest trusted.rules trusted.sources lookup target cert limit
  checkRows (fun g p => match one g p with
    | .ok v | .error v => v) targets candidates

private def decode (x : Read α) : ExceptT Verdict IO α := ExceptT.mk (pure x)

def run (args : List String) (many : Bool) : ExceptT Verdict IO (List Verdict) := do
  let [ctx,goal,proof,digest,budget] := args | throw .invalid
  unless digest.length == 64 && digest.toList.all
      (fun c => c.isDigit || "abcdef".toList.contains c) do throw .invalid
  let some limit := budget.toNat? | throw .invalid
  if limit > 256 then throw .exhausted
  let cap := if many then 16777216 else 65536
  let .ok json := Json.parse (← load ctx cap) | throw .invalid
  let trusted ← decode (context json (if many then 100000 else 256))
  let goals ← load goal cap
  let proofs ← load proof cap
  if many then return ← decode (batch trusted digest limit goals proofs)
  let target ← decode (parse goals >>= quad trusted.standard)
  let cert ← decode (parse proofs >>= fun p => certificate p trusted.standard limit)
  return [check ⟨digest, trusted.sources.toList, trusted.rules⟩ target cert limit]

def status : Verdict → String × UInt32
  | .accepted => ("accepted",0)
  | .invalid => ("invalid",1)
  | .unsupported => ("unsupported",2)
  | .exhausted => ("exhausted",3)

end ReplayCLI

def main (args : List String) : IO UInt32 := do
  let many := args.head? == some "--batch"
  let args := if many then args.drop 1 else args
  let args := if args.length == 4 then args ++ ["64"] else args
  let result ← try (ReplayCLI.run args many).run catch _ => pure (.error .invalid)
  match result with
  | .error v =>
    let (label, code) := ReplayCLI.status v
    if many then IO.eprintln label else IO.println label
    return code
  | .ok verdicts =>
    for v in verdicts do IO.println (ReplayCLI.status v).1
    if many then return if verdicts.all (· == .accepted) then 0 else 1
    return (ReplayCLI.status (verdicts.headD .invalid)).2
