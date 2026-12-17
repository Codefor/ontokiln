import crates.compiler.src.v4_materialize.RdfBindingProof

/-! The name-to-slot map is local to each rule. Read back just the names
in its body. Unused slots, including any extra allocated capacity, have
no bearing on the named substitution. -/

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RuleBinding.Source (Slots envOf coordinates valueOf)
open RDF.Datalog
namespace RdfRefinement

def Agrees (code : Code) (slot : Index) (r : Rule) (σ : Env) (env : Register) : Prop :=
  ∀ x ∈ vars r, env (slot x) = some (code (σ x))

def Ground (r : Rule) (σ : Env) (known : List RDF.Quad) :=
  ∃ b, Body r σ b ∧ b ⊆ known

def Reached (code : Code) (known : List RDF.Quad) (p : Program) (last : Slots) :=
  RuleJoin.Reaches (fun _ => known.map (encode code)) p.body.val 0 (RuleRound.initialSlots p) last

variable {tags : Slice U8} {code : Code} {slot : Index}
  {r : Rule} {p : Program} {rs : List Rule} {seed known : List RDF.Quad}
  {σ : Env} {env : Register}

theorem ground_iff (r : Rule) (σ : Env) (known : List RDF.Quad) :
    Ground r σ known ↔ ∀ a ∈ r.body, ∃ q ∈ known, subst σ a = some q := by
  unfold Ground Body
  induction r.body with
  | nil => simp
  | cons a rest ih =>
    simp only [List.forall_mem_cons, ← ih]
    cases hx : subst σ a <;> cases hy : List.mapM (subst σ) rest <;>
      simp [List.mapM_cons, hx, hy, List.cons_subset]

private theorem trace_iff (atoms : List Atom) :
    Trace code slot known env atoms ↔ ∀ a ∈ atoms, ∃ q ∈ known, Match code slot env a q := by
  induction atoms with
  | nil => simp [Trace]
  | cons a atoms ih => simp [Trace, ih]; grind

private def coord (code : Code) (slot : Index) (env : Register) (c : Cell) (v : Value) :=
  RuleBinding.Covers env (RuleBinding.Source.decode (cell code slot c), code v)

private theorem split_match (a : Atom) (q : RDF.Quad) :
    Match code slot env a q ↔
      coord code slot env a.graph (RDF.flatten q).graph ∧
      coord code slot env a.s (some (RDF.flatten q).subject) ∧
      coord code slot env a.p (some (RDF.flatten q).predicate) ∧
      coord code slot env a.o (some (RDF.flatten q).object) := by
  simp [Match, coordinates, patternOf, encode, coord]

private theorem bound_names {d : List Value} (inside : ∀ q ∈ known, Inside d q)
    (tr : Trace code slot known env r.body) :
    ∀ x ∈ vars r, ∃ v ∈ d, env (slot x) = some (code v) := by
  intro x hx
  obtain ⟨a,ha,hx⟩ := List.mem_flatMap.mp ((RDF.mem_distinct _ _).mp hx)
  obtain ⟨q,hq,h⟩ := (trace_iff _).mp tr a ha
  obtain ⟨g,s,p,o⟩ := inside q hq
  obtain ⟨hg,hs,hp,ho⟩ := (split_match _ _).mp h
  have useCell {c : Cell} {v : Value} (hv : v ∈ d) (hc : coord code slot env c v)
      (eq : c = .var x) : ∃ v ∈ d, env (slot x) = some (code v) := by
    subst c
    exact ⟨_,hv,hc⟩
  obtain ⟨c,hc,he⟩ := List.mem_filterMap.mp hx
  cases c with
  | fixed => contradiction
  | var y =>
    change some y = some x at he
    obtain rfl := Option.some.inj he
    simp only [cells, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with e | e | e | e
    · exact useCell g hg e.symm
    · exact useCell s hs e.symm
    · exact useCell p hp e.symm
    · exact useCell o ho e.symm

theorem trace_ground (law : Codec (domain seed rs) tags code)
    (inside : ∀ q ∈ known, Inside (domain seed rs) q) (hr : r ∈ rs)
    (assigned : Assignment (domain seed rs) (vars r) σ) (ag : Agrees code slot r σ env) :
    Trace code slot known env r.body ↔ Ground r σ known := by
  rw [trace_iff, ground_iff]
  refine forall_congr' fun a => forall_congr' fun ha =>
    exists_congr fun q => and_congr_right fun hq => ?_
  have step (c : Cell) (hc : c ∈ cells a) (v : Value) (hv : v ∈ domain seed rs) :
      coord code slot env c v ↔ read σ c = v := by
    have inD := reads_inside hr assigned (List.mem_cons_of_mem _ ha) c hc
    have unique : code (read σ c) = code v ↔ read σ c = v :=
      ⟨law.inject _ inD _ hv, congrArg code⟩
    cases c with
    | fixed => exact unique
    | var x =>
      have hx : x ∈ vars r := body_vars ha (List.mem_filterMap.mpr ⟨.var x,hc,rfl⟩)
      change env (slot x) = some (code v) ↔ _
      rw [ag x hx, Option.some.injEq]
      exact unique
  obtain ⟨g,s,p,o⟩ := inside q hq
  rw [split_match, subst_iff, step _ (by simp [cells]) _ g, step _ (by simp [cells]) _ s,
      step _ (by simp [cells]) _ p, step _ (by simp [cells]) _ o]

theorem readback (law : Codec (domain seed rs) tags code)
    (inside : ∀ q ∈ known, Inside (domain seed rs) q) (hr : r ∈ rs)
    (layout : Layout code slot r p) {last : Slots} (reached : Reached code known p last) :
    ∃ σ, Assignment (domain seed rs) (vars r) σ ∧ Ground r σ known ∧
      Agrees code slot r σ (envOf last) := by
  classical
  rw [Reached, layout.body] at reached
  have tr := (trace_of_reaches _ _ _ _ _ reached).2
  have found := bound_names inside tr
  let σ : Env := fun x => if h : x ∈ vars r then (found x h).choose else none
  have assigned : Assignment (domain seed rs) (vars r) σ :=
    ⟨fun x h => by simpa [σ, h] using (found x h).choose_spec.1,
     fun x h => by simp [σ,h]⟩
  have ag : Agrees code slot r σ (envOf last) := fun x h => by
    simpa [σ, h] using (found x h).choose_spec.2
  exact ⟨σ, assigned, (trace_ground law inside hr assigned ag).mp tr, ag⟩

theorem realize (law : Codec (domain seed rs) tags code)
    (inside : ∀ q ∈ known, Inside (domain seed rs) q) (hr : r ∈ rs)
    (layout : Layout code slot r p) (valid : RuleRound.ValidRule p)
    (assigned : Assignment (domain seed rs) (vars r) σ) (ground : Ground r σ known) :
    ∃ last, Reached code known p last ∧ Agrees code slot r σ (envOf last) := by
  classical
  let has (j : Usize) := ∃ x ∈ vars r, slot x = j
  let target : Register := fun j => if h : has j then some (code (σ h.choose)) else none
  have ag : Agrees code slot r σ target := by
    intro x hx
    have useName : has (slot x) := ⟨x,hx,rfl⟩
    have eq := layout.distinct _ useName.choose_spec.1 _ hx useName.choose_spec.2
    simp [target, dite_eq_left useName, eq]
  have ready : RuleBinding.Extends (envOf (RuleRound.initialSlots p)) target := by
    intro j t h
    simp [envOf, RuleRound.initialSlots, List.getElem?_replicate] at h
    split at h <;> contradiction
  have bounds (a : Atom) (ha : a ∈ r.body) :=
    valid.2.atoms (patternOf code slot a) (layout.body.symm ▸ List.mem_map_of_mem ha)
  obtain ⟨last, path, ext⟩ := reaches_of_trace _ _ _ 0 bounds _ ready
    ((trace_ground law inside hr assigned ag).mpr ground)
  refine ⟨last, by rwa [Reached, layout.body], ?_⟩
  intro x hx
  obtain ⟨v, _, eq⟩ := bound_names inside (trace_of_reaches _ _ _ _ _ path).2 x hx
  exact eq.trans ((ext _ _ eq).symm.trans (ag x hx))

end RdfRefinement
