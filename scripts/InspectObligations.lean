import Lean

/- The driver prepends the imports of a proof group and passes a list of
(module, short name) pairs. Each group is audited in its own environment. -/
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

-- Start from proposition types, never from their proofs. Follow definitions
-- including private helpers, opaque values, and constructors (which contain
-- the fields of assumptions expressed as structures). Generated Rust and
-- libraries have separate review and re-extraction boundaries.
private def contractDecl (ci : ConstantInfo) : Json :=
  let norm := fun (e : Expr) => encode (e.instantiateLevelParams ci.levelParams
    (ci.levelParams.zipIdx.map fun (_, j) => .param (.num `u j)))
  let detail : Json := match ci with
    | .defnInfo d => Json.arr #["def", norm d.value]
    | .opaqueInfo d => Json.arr #["opaque", norm d.value]
    | .inductInfo d => Json.arr #["inductive", toJson (d.ctors.map reprStr), toJson d.numParams]
    | .ctorInfo d => Json.arr #["constructor", toJson d.cidx, toJson d.numFields]
    | .recInfo d => Json.arr #["recursor", toJson (d.all.map reprStr)]
    | .thmInfo _ => "theorem"
    | .axiomInfo _ => "axiom"
    | .quotInfo _ => "quotient"
  Json.arr #[toJson ci.levelParams.length, norm ci.type, detail]

-- Classify by the module that actually supplied the declaration. A new
-- handwritten module, even one outside src/crates, is local by default.
-- Generated modules are exact names, not namespaces or suffix patterns.
private def boundary (owner : Name) : Option String :=
  if owner ∈ [`ApiRust, `DecisionRust, `BlankScopeRust, `BlankWalkRust, `CompilerRust, `DatasetRust,
      `DictionaryRust, `FrozenInputRust, `FullPack, `ManifestRust,
      `PackWireRust, `QueryRust, `RebuildRust, `RuleRust, `ShaclRust, `VisitorRust] then some "rust"
  else if owner.getRoot ∈ [`Init, `Lean, `Std, `Aeneas, `Mathlib, `Batteries, `Qq,
      `Plausible, `Aesop] then some "library"
  else none

private def inspectSpecs (env : Environment) (owners : NameSet) (roots : Array Name) :
    Lean.Elab.Command.CommandElabM Unit := do
  let mut todo := roots
  let mut seen := NameSet.empty
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some idx := env.getModuleIdxFor? n | throwError "missing defining module for {n}"
    let owner := env.header.moduleNames[idx.toNat]!
    if !owners.contains owner then
      if let some kind := boundary owner then
        let edge := Json.arr #[toJson kind, toJson owner.toString, toJson n.toString]
        IO.println s!"BOUNDARY {edge.compress}"
        continue
    let some ci := env.find? n | throwError "missing specification dependency {n}"
    let refs := if ci.isTheorem then ci.type.getUsedConstantsAsSet else ci.getUsedConstantsAsSet
    for ref in refs do
      if !seen.contains ref then todo := todo.push ref
    let record := Json.arr #[toJson owner.toString, toJson n.toString, contractDecl ci]
    IO.println s!"SPEC {record.compress}"

open Lean.Meta

-- Inspect only unconditional premises of the elaborated theorem. Project
-- proof records and conjunctions, never assume either side of a disjunction.
private def addFields (goal : MVarId) (h : Expr) (fuel : Nat) : MetaM MVarId := do
  match fuel with
  | 0 => return goal
  | Nat.succ fuel =>
    let ty ← inferType h
    let some structName := ty.getAppFn.constName? | return goal
    let mut g := goal
    for field in getStructureFields (← getEnv) structName do
      let v ← mkProjection h field
      if ← isProof v then
        let (_, next) ← g.note (← mkFreshUserName field) v
        g ← addFields next v fuel
    return g

private def checkPremises (n : Name) (ty : Expr) : MetaM Nat :=
  forallTelescope ty fun args conclusion => do
    -- Use syntactic equality only. Unfolding may turn a legitimate refinement
    -- into a reflexive equality when the implementation reduces to its spec.
    let conclusion := conclusion.consumeMData
    if conclusion.isConstOf ``True ||
        ((conclusion.isAppOfArity ``Eq 3 || conclusion.isAppOfArity ``Iff 2) &&
         conclusion.appFn!.appArg! == conclusion.appArg!) then
      throwError "trivial proposition in {n}"
    let mut goal := (← mkFreshExprSyntheticOpaqueMVar (mkConst ``False)).mvarId!
    let mut count := 0
    for arg in args do
      if ← isProof arg then
        count := count + 1
        if (← inferType arg).consumeMData == conclusion then
          throwError "restated premise in {n}"
        goal ← addFields goal arg 4
    if ← goal.contradictionCore {} then
      throwError "contradictory premises in {n}"
    return count

-- The premise check can recurse through Nat.le indices with fixed cutoffs.
set_option maxRecDepth 8192 in
run_cmd do
  let env ← getEnv
  let some path ← IO.getEnv "CORE_OBLIGATIONS" | throwError "missing obligation list"
  let mut owners := NameSet.empty
  let mut roots := #[]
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
    let count ← Lean.Elab.Command.liftTermElabM do checkPremises n ci.type
    IO.println s!"PREMISES {owner} {short} {count}"
    owners := owners.insert owner.toName
    roots := roots ++ ty.getUsedConstants
    IO.println s!"OBLIGATION {owner} {short} {n} {Json.compress (encode ty)}"

  inspectSpecs env owners roots

  -- The lifecycle build loads FullPack before elaborating DatasetRust.
  -- Check that resolving names in this larger environment has not changed
  -- any generated reasoner definitions, including the internal loop bodies.
  if let some i := env.header.moduleNames.findIdx? (· == `DatasetRust) then
    for n in env.header.moduleData[i]!.constNames do
      if !(`ontokiln_reasoner).isPrefixOf n then continue
      let some ci := env.find? n | throwError "missing Dataset declaration {n}"
      if ci.isTheorem then
        -- Include the types of generated proofs too. In particular, the first
        -- proof of the bound on 3#usize moves from project to Scan.
        if !n.toString.contains "._proof_" then continue
      let row := Json.arr #[toJson n.toString, contractDecl ci]
      IO.println s!"DATASET {row.compress}"

end InspectObligations
