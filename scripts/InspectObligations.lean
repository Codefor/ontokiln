import Lean

/- The driver prepends imports from one production capture and passes a list
of (module, short name) pairs. Different captures may define the same Rust
symbols, so never load their environments together. -/
open Lean

namespace InspectObligations

-- Closed, elaborated types use de Bruijn indices. Ignore binder spelling
-- and source metadata, but retain arguments, implicit parameters and levels.
private partial def encode : Expr → Json
  | .bvar i => toJson i
  | .sort l => Json.arr #["sort", reprStr l]
  | .const n ls => Json.arr #["const", reprStr n, reprStr ls]
  | .app f a => Json.arr #["app", encode f, encode a]
  | .lam _ t b bi => Json.arr #["lam", reprStr bi, encode t, encode b]
  | .forallE _ t b bi => Json.arr #["forall", reprStr bi, encode t, encode b]
  | .letE _ t v b _ => Json.arr #["let", encode t, encode v, encode b]
  | .lit l => Json.arr #["lit", reprStr l]
  | .mdata _ b => encode b
  | .proj n i b => Json.arr #["proj", reprStr n, toJson i, encode b]
  | .mvar _ | .fvar _ => panic! "unexpected open expression"

run_cmd do
  let env ← getEnv
  let some path ← IO.getEnv "CORE_OBLIGATIONS" | throwError "missing obligation list"
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.isEmpty then continue
    let [owner, short] := line.splitOn " " | throwError "invalid obligation {line}"
    let some i := env.header.moduleNames.findIdx? (· == owner.toName)
      | throwError "missing module {owner}"
    let names := env.header.moduleData[i]!.constNames.filter (short.toName.isSuffixOf ·)
    let [n] := names.toList | throwError "expected a unique theorem in {owner} for {short}: {names}"
    let some ci := env.find? n | throwError "missing declaration {n}"
    unless ci.isTheorem && !isPrivateName n do
      throwError "{n} must be a public theorem"
    for ax in ← collectAxioms n do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {ax}"
    let ty := ci.type.instantiateLevelParams ci.levelParams
      (ci.levelParams.zipIdx.map fun (_, j) => .param (.num `u j))
    if ty.hasMVar || ty.hasFVar || ty.hasLooseBVars || ty.isConstOf ``True then
      throwError "{n} has an open or trivial proposition"
    IO.println s!"OBLIGATION {owner} {short} {n} {Json.compress (encode ty)}"

end InspectObligations
