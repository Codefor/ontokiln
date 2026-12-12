import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ShaclRust
import src.shacl.targets

open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas

namespace Targets.Source

theorem data_closure : targets.data_view ⦃ view => view = .Closure ⦄ := by
  simp [targets.data_view]

variable {G T S E : Type}

def keys (spec : Graph T E) (s : T) : targets.Kind → List T
  | .Class => spec.classes s
  | .Subjects => spec.subjectPredicates s
  | .Objects => spec.objectPredicates s
  | .Custom => spec.customTargets s

def lookup (spec : Graph T E) : targets.Kind → T → Except E (Nodes T)
  | .Class => spec.instances
  | .Subjects => spec.subjects
  | .Objects => spec.objects
  | .Custom => spec.custom

def value (see : S → Nodes T) : core.result.Result S E → Except E (Nodes T)
  | .Ok ns => .ok (see ns)
  | .Err e => .error e

/-- Graph lookups (including subclass traversal) and the result of a
    single custom SPARQL target are the boundaries of the selection proof. -/
structure Reads (api : targets.Graph G T S E) (g : G) (spec : Graph T E)
    (see : S → Nodes T) : Prop where
  node : ∀ s, api.node_shape g s ⦃ r => r = spec.nodeShape s ⦄
  prop : ∀ s, api.property_shape g s ⦃ r => r = spec.propertyShape s ⦄
  target : ∀ s, api.targeted g s ⦃ r => r = spec.targeted s ⦄
  cls : ∀ s, api.is_class g s ⦃ r => r = spec.isClass s ⦄
  nodes : ∀ s, api.nodes g s ⦃ r => see r = spec.nodes s ⦄
  args : ∀ s k, api.keys g s k ⦃ r => r.val = keys spec s k ⦄
  instances : ∀ t, api.instances g t ⦃ r => value see r = spec.instances t ⦄
  subjects : ∀ t, api.subjects g t ⦃ r => value see r = spec.subjects t ⦄
  objects : ∀ t, api.objects g t ⦃ r => value see r = spec.objects t ⦄
  custom : ∀ t, api.custom g t ⦃ r => value see r = spec.custom t ⦄
  join : ∀ a b, api.union a b ⦃ r => see r = union (see a) (see b) ⦄
  single : ∀ t, api.single t ⦃ r => see r = fun x => x = t ⦄
  missing : api.missing ⦃ e => e = spec.missing ⦄

variable {api : targets.Graph G T S E} {g : G} {spec : Graph T E} {see : S → Nodes T}

private theorem expand_loop (law : Reads api g spec see) (ns : S) (k : targets.Kind)
    (xs : Slice T) (i : Usize) :
    targets.expand_loop api g ns k xs i ⦃ r =>
      value see r = collect (lookup spec k) (see ns) (xs.val.drop i.val) ⦄ := by
  rw [targets.expand_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < xs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, collect]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec xs i inside)
    intro t eq
    rw [← eq]
    have query : (match k with
        | .Class => api.instances g t
        | .Subjects => api.subjects g t
        | .Objects => api.objects g t
        | .Custom => api.custom g t) ⦃ r => value see r = lookup spec k t ⦄ := by
      cases k
      · exact law.instances t
      · exact law.subjects t
      · exact law.objects t
      · exact law.custom t
    apply Aeneas.Std.WP.spec_bind query
    intro r ok
    rw [← ok]
    cases r with
    | Err => simp [value]
    | Ok more =>
      apply Aeneas.Std.WP.spec_bind (law.join ns more)
      intro result combined
      step as ⟨j, advanced⟩
      apply Aeneas.Std.WP.spec_mono (expand_loop law result k xs j)
      intro r h
      rw [h, combined, advanced]
      rfl
  · have past : xs.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le past, value, collect]
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

theorem expand_correct (law : Reads api g spec see) (s : T) (ns : S) (k : targets.Kind) :
    targets.expand api g s ns k ⦃ r =>
      value see r = collect (lookup spec k) (see ns) (keys spec s k) ⦄ := by
  unfold targets.expand
  apply Aeneas.Std.WP.spec_bind (law.args s k)
  intro xs h
  have zero : (0#usize).val = 0 := by decide
  simpa only [alloc.vec.Vec.deref, Slice.from_val, h, zero, List.drop_zero]
    using expand_loop law ns k (alloc.vec.Vec.deref xs) 0#usize

theorem implicit_correct (law : Reads api g spec see) (s : T) (ns : S) :
    targets.implicit api g s ns ⦃ r =>
      value see r = if spec.isClass s then collect spec.instances (see ns) [s]
        else .ok (see ns) ⦄ := by
  unfold targets.implicit
  apply Aeneas.Std.WP.spec_bind (law.cls s)
  intro b same
  rw [same]
  split
  · apply Aeneas.Std.WP.spec_bind (law.instances s)
    intro res hit
    rw [collect, ← hit]
    cases res with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, value]
    | Ok more =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
      apply Aeneas.Std.WP.spec_bind (law.join ns more)
      intro out eq
      simp [value, collect, eq]
  · simp [value]

theorem automatic_correct (law : Reads api g spec see) (s : T) :
    targets.automatic api g s ⦃ r => value see r = automatic spec s ⦄ := by
  unfold targets.automatic automatic
  apply Aeneas.Std.WP.spec_bind (law.nodes s)
  intro base init
  apply Aeneas.Std.WP.spec_bind (expand_correct law s base .Class)
  intro first h
  simp only [lookup, keys, init] at h
  rw [← h]
  cases first with
  | Err =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, value, Bind.bind, Except.bind]
  | Ok a =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Aeneas.Std.bind_ok]
    simp only [value, Bind.bind, Except.bind]
    apply Aeneas.Std.WP.spec_bind (implicit_correct law s a)
    intro second h
    unfold includeClass
    rw [← h]
    cases second with
    | Err =>
      simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, value, Bind.bind]
    | Ok b =>
      simp only [Aeneas.Std.bind_ok]
      simp only [value]
      apply Aeneas.Std.WP.spec_bind (expand_correct law s b .Subjects)
      intro third h
      simp only [lookup, keys] at h
      rw [← h]
      cases third with
      | Err =>
        simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, value, Bind.bind]
      | Ok c =>
        simp only [Aeneas.Std.bind_ok]
        simp only [value]
        apply Aeneas.Std.WP.spec_bind (expand_correct law s c .Objects)
        intro fourth h
        simp only [lookup, keys] at h
        rw [← h]
        cases fourth with
        | Err =>
          simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, value, Bind.bind]
        | Ok d =>
          simp only [Aeneas.Std.bind_ok, value]
          simpa only [value, lookup, keys] using expand_correct law s d .Custom

theorem choose_correct (law : Reads api g spec see) (s : T) (focus : Option T) :
    targets.choose api g s focus ⦃ r => value see r = expected spec s focus ⦄ := by
  unfold targets.choose expected
  apply Aeneas.Std.WP.spec_bind (law.node s)
  intro node eq
  rw [← eq]
  cases node with
  | true =>
    cases focus with
    | none => exact automatic_correct law s
    | some x =>
      apply Aeneas.Std.WP.spec_bind (law.single x)
      intro r ok
      simp [value, ok]
  | false =>
    apply Aeneas.Std.WP.spec_bind (law.prop s)
    intro prop same
    rw [← same]
    cases prop with
    | false =>
      apply Aeneas.Std.WP.spec_bind (law.target s)
      intro targeted sameTarget
      rw [← sameTarget]
      cases targeted with
      | false =>
        apply Aeneas.Std.WP.spec_bind law.missing
        intro e h
        simp [value, h]
      | true =>
        cases focus with
        | none => exact automatic_correct law s
        | some x =>
          apply Aeneas.Std.WP.spec_bind (law.single x)
          intro r ok
          simp [value, ok]
    | true =>
      cases focus with
      | none => exact automatic_correct law s
      | some x =>
        apply Aeneas.Std.WP.spec_bind (law.single x)
        intro r ok
        simp [value, ok]

theorem discover_correct (inventory : targets.Inventory G S) (graph : G)
    (observe : S → Nodes T) (typed subjects : String → S) (merge : S → S → S)
    (types : ∀ (s : String) (h : s.toByteArray.size ≤ U32.max),
      inventory.typed graph (toStr s h) = .ok (typed s))
    (targetsLaw : ∀ (s : String) (h : s.toByteArray.size ≤ U32.max),
      inventory.subjects_of graph (toStr s h) = .ok (subjects s))
    (combine : ∀ x y, inventory.merge x y = .ok (merge x y))
    (members : ∀ x y t, observe (merge x y) t ↔ observe x t ∨ observe y t) :
    targets.discover inventory graph ⦃ result => ∀ t, observe result t ↔
      discovered (fun k => observe (typed k)) (fun k => observe (subjects k)) t ⦄ := by
  simp [targets.discover, types, targetsLaw, combine, members, discovered, or_assoc]

open Lean in
run_cmd do
  for n in [``discover_correct, ``choose_correct, ``member, ``data_closure] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {a}"

end Targets.Source
