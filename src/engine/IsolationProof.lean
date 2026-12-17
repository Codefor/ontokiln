import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ManifestRust
import src.engine.isolation

open Aeneas Aeneas.Std ontokiln.engine
open scoped Aeneas

namespace Isolation.Source

variable {K V E T F S M B : Type}

def value : core.result.Result V E → Except E V
  | .Ok v => .ok v
  | .Err e => .error e

def view (get : M → K → Option V) (c : isolation.Cache K M) : Cache K V :=
  ⟨c.config, get c.entries⟩

section
variable [DecidableEq K] {m : isolation.Map M K V} {get : M → K → Option V}
    {builder : isolation.Compile B V E} {compile : K → K → Except E V}

structure MapLaw (m : isolation.Map M K V) (get : M → K → Option V) : Prop where
  eq : ∀ k l, m.same k l ⦃ b => b = true ↔ k = l ⦄
  clear : m.empty ⦃ t => get t = fun _ => none ⦄
  read : ∀ t k, m.get t k ⦃ v => v = get t k ⦄
  store : ∀ t k v, m.store t k v ⦃ t' =>
    get t' = fun k' => if k' = k then some v else get t k' ⦄

/-- A total function with point updates realizes the cache laws without
assuming anything about the external hash table. -/
theorem cache_witness (K V : Type) [DecidableEq K] :
    ∃ api : isolation.Map (K → Option V) K V, MapLaw api id := by
  let api : isolation.Map (K → Option V) K V := {
    same := fun k l => .ok (decide (k = l))
    empty := .ok (fun _ => none)
    get := fun t k => .ok (t k)
    store := fun t k v => .ok (fun j => if j = k then some v else t j) }
  refine ⟨api, ?_, ?_, ?_, ?_⟩ <;> simp [api]

/-- This is the critical section of SchemaCache::get_or_compile. The
    mutex, hash identity of configurations and immutable Arc copies are
    external. The cache replacement algorithm is part of the proof. -/
theorem fetch_correct (law : MapLaw m get) (c : isolation.Cache K M)
    (cfg key : K) (b : B) (build : builder.build b ⦃ v => value v = compile cfg key ⦄) :
    isolation.fetch m builder c cfg key b ⦃ r =>
      (value r.1, view get r.2) = transaction compile (view get c) cfg key ⦄ := by
  have compare : (match c.config with
      | none => Result.ok (none, false)
      | some prev => do
        let same ← m.same prev cfg
        Result.ok (c.config, same)) ⦃ r =>
        r.1 = c.config ∧ (r.2 = true ↔ c.config = some cfg) ⦄ := by
    cases h : c.config with
    | none => simp
    | some k =>
      apply Aeneas.Std.WP.spec_bind (law.eq k cfg)
      intro yes eq
      simp [eq]
  unfold isolation.fetch
  apply Aeneas.Std.WP.spec_bind compare
  rintro ⟨config,same⟩ ⟨configEq,eq⟩
  let table := if c.config = some cfg then get c.entries else fun _ => none
  have choose : (if same then Result.ok (config,c.entries) else do
        let t ← m.empty
        Result.ok (some cfg,t)) ⦃ r => r.1 = some cfg ∧ get r.2 = table ⦄ := by
    change config = c.config at configEq
    change same = true ↔ c.config = some cfg at eq
    split
    · rename_i yes
      simp [table, configEq, eq.mp yes]
    · rename_i no
      apply Aeneas.Std.WP.spec_bind law.clear
      intro cleared empty
      simp [table, mt eq.mpr no, empty]
  apply Aeneas.Std.WP.spec_bind choose
  rintro ⟨active,t⟩ ⟨current,ready⟩
  change active = some cfg at current
  change get t = table at ready
  apply Aeneas.Std.WP.spec_bind (law.read t key)
  intro cached observed
  rw [ready] at observed
  unfold view transaction
  simp only [current]
  unfold table at observed ready
  simp only [← observed]
  cases cached with
  | some hit => simp [value, ready]
  | none =>
    apply Aeneas.Std.WP.spec_bind build
    intro made correct
    rw [← correct]
    cases made with
    | Err e => simp [value, ready]
    | Ok v =>
      apply Aeneas.Std.WP.spec_bind (law.store t key v)
      intro updated wrote
      simp [value, wrote, ready]

theorem fetch_sound (law : MapLaw m get) (c : isolation.Cache K M)
    (ok : Sound compile (view get c)) (cfg key : K) (b : B)
    (build : builder.build b ⦃ v => value v = compile cfg key ⦄) :
    isolation.fetch m builder c cfg key b ⦃ r =>
      value r.1 = compile cfg key ∧ Sound compile (view get r.2) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (fetch_correct law c cfg key b build)
  intro r h
  have result := transaction_correct compile (view get c) ok cfg key
  rw [← h] at result
  exact result
end

theorem fresh_validation {A R C : Type} (r : isolation.Empty R) (c : isolation.Empty C)
    (a : isolation.Empty A) (rEmpty : R → Prop) (cEmpty : C → Prop) (aEmpty : A → Prop)
    (hr : r.empty ⦃ x => rEmpty x ⦄) (hc : c.empty ⦃ x => cEmpty x ⦄)
    (ha : a.empty ⦃ x => aEmpty x ⦄) :
    isolation.validation r c a ⦃ state =>
      rEmpty state.1 ∧ cEmpty state.2.1 ∧ aEmpty state.2.2.1 ∧ state.2.2.2.val = 0 ⦄ := by
  unfold isolation.validation
  apply Aeneas.Std.WP.spec_bind hr
  intro runners newR
  apply Aeneas.Std.WP.spec_bind hc
  intro cached newC
  apply Aeneas.Std.WP.spec_bind ha
  intro active newA
  rw [Aeneas.Std.WP.spec_ok]
  exact ⟨newR,newC,newA,show (0#usize).val = 0 by decide⟩

def contents : core.result.Result (alloc.vec.Vec F) E → Except E (List F)
  | .Ok rows => .ok rows.val
  | .Err e => .error e

def Fits (run : Action T F S E) (s : S) (acc : List F) : List T → Prop
  | [] => True
  | q :: qs =>
    match run s q acc with
    | (.error _, _) => True
    | (.ok more, next) => acc.length + more.length ≤ Usize.max ∧
        Fits run next (acc ++ more) qs

structure PassLaw (pass : isolation.Pass B T F E) (state : B → S) (run : Action T F S E) :
    Prop where
  one : ∀ b t visible, pass.run b t visible ⦃ r =>
    (contents r.1, state r.2) = run (state b) t visible.val ⦄
  append : ∀ (a b : alloc.vec.Vec F), a.val.length + b.val.length ≤ Usize.max →
    pass.extend a b ⦃ out => out.val = a.val ++ b.val ⦄

variable {pass : isolation.Pass B T F E} {state : B → S} {run : Action T F S E}

private theorem derive_loop (law : PassLaw pass state run) (queries : Slice T) (b : B)
    (acc : alloc.vec.Vec F) (i : Usize)
    (fits : Fits run (state b) acc.val (queries.val.drop i.val)) :
    isolation.derive_loop pass queries b acc i ⦃ r =>
      contents r = chain run (state b) acc.val (queries.val.drop i.val) ⦄ := by
  rw [isolation.derive_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < queries.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside, Fits] at fits
    rw [List.drop_eq_getElem_cons inside, chain]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec queries i inside)
    intro query read
    rw [← read] at fits ⊢
    apply Aeneas.Std.WP.spec_bind (law.one b query (alloc.vec.Vec.deref acc))
    rintro ⟨out,next⟩ h
    simp only [alloc.vec.Vec.deref, Slice.from_val] at h
    rw [← h] at fits ⊢
    cases out with
    | Err => simp [contents]
    | Ok rows =>
      simp only [contents] at fits
      apply Aeneas.Std.WP.spec_bind (law.append acc rows fits.1)
      intro longer more
      step as ⟨j, advanced⟩
      apply Aeneas.Std.WP.spec_mono (derive_loop law queries next longer j (by
        rw [more, advanced]; exact fits.2))
      intro r ok
      rw [ok, more, advanced]
      rfl
  · have endOfList : queries.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le endOfList]
    simp [contents, chain]
termination_by queries.val.length - i.val
decreasing_by scalar_decr_tac

/-- Every invocation starts with no visible derived facts. Only completed
    prior passes contribute to later ones. A failed pass yields no overlay. -/
theorem derive_correct (law : PassLaw pass state run) (queries : Slice T) (b : B)
    (fits : Fits run (state b) [] queries.val) :
    isolation.derive pass queries b ⦃ r => contents r = chain run (state b) [] queries.val ⦄ := by
  have zero : (0#usize).val = 0 := by decide
  have emptyVec : (alloc.vec.Vec.new F).val = [] := rfl
  simpa only [isolation.derive, zero, emptyVec, List.drop_zero]
    using derive_loop law queries b (alloc.vec.Vec.new F) 0#usize
      (by simpa only [zero, emptyVec, List.drop_zero] using fits)

open Lean in
run_cmd do
  for n in [``fetch_sound, ``all_schedules, ``derive_correct, ``fresh_validation] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {a}"

end Isolation.Source
