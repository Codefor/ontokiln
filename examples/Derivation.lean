import crates.compiler.src.v4_materialize.Datalog

/- Offline certificate replay over typed quads. The caller independently
chooses the trusted input, rule profile and target. No closure is loaded.
Indices name earlier steps in presentation order, starting from zero. -/
namespace RDF.Replay
open Datalog

structure Context where
  digest : String
  sources : List (String × Quad)
  rules : List Rule

inductive Step where
  | leaf (document : String) (fact : Quad)
  | derive (ruleId : String) (refs : List Nat) (bindings : List (String × Value)) (fact : Quad)

structure Certificate where
  digest : String
  steps : List Step

inductive Verdict where
  | accepted | invalid | unsupported | exhausted
  deriving DecidableEq, Repr

def seed (ctx : Context) := ctx.sources.map Prod.snd

def result : Step → Quad
  | .leaf _ q | .derive _ _ _ q => q

/-- Require one explicit binding per body variable. A supplied assignment
is only a witness. Reinstantiating the whole body checks every occurrence,
including constants and graph positions, in premise order. -/
def environment (r : Rule) (bs : List (String × Value)) : Env :=
  fun x => if x ∈ vars r then (bs.lookup x).join else none

private def matchesRule (values : List Value) (id : String) (bs : List (String × Value))
    (body : List Quad) (q : Quad) (r : Rule) : Bool :=
  let ns := bs.map Prod.fst
  let σ := environment r bs
  r.id == id && decide ns.Nodup && ns.all (vars r).contains &&
    (vars r).all ns.contains && (vars r).all (fun x => values.contains (σ x)) &&
    decide (instantiate r σ = some ⟨body,some q⟩)

def resolve (done : List Quad) : List Nat → Option (List Quad)
  | [] => some []
  | i :: is => do return (← done[i]?) :: (← resolve done is)

private def verify (ctx : Context) (values : List Value) (done : List Quad) : Step → Bool
  | .leaf doc q => decide ((doc,q) ∈ ctx.sources)
  | .derive id refs bs q =>
    match resolve done refs with
    | none => false
    | some body => ctx.rules.any (matchesRule values id bs body q)

/-- Check unused steps too, and require the last fact to be the requested goal. -/
private def replay (ctx : Context) (values : List Value) (target : Quad) (done : List Quad) : List Step → Bool
  | [] => decide (done.getLast? = some target)
  | step :: rest => verify ctx values done step && replay ctx values target (done ++ [result step]) rest

private abbrev valuesOf (ctx : Context) := domain (seed ctx) ctx.rules

/-- Compute the active domain once per request, from the trusted input alone. -/
def check (ctx : Context) (target : Quad) (cert : Certificate) (limit : Nat) : Verdict :=
  if cert.steps.length > limit then .exhausted
  else if !valid ctx.rules then .unsupported
  else if ctx.digest.isEmpty || ctx.digest != cert.digest then .invalid
  else if replay ctx (valuesOf ctx) target [] cert.steps then .accepted else .invalid

private theorem premises {done body : List Quad} {refs : List Nat}
    (ok : resolve done refs = some body) : body ⊆ done := by
  induction refs generalizing body with
  | nil => simp [resolve] at ok; subst body; exact List.nil_subset _
  | cons i is ih =>
    cases hi : done[i]? with
    | none => simp [resolve,hi] at ok
    | some q =>
      cases h : resolve done is with
      | none => simp [resolve,hi,h] at ok
      | some tail =>
        simp [resolve,hi,h] at ok
        subst body
        exact List.cons_subset.mpr ⟨List.mem_of_getElem? hi,ih h⟩

private theorem step_sound (ctx : Context) (m : Relation)
    (model : Satisfies (seed ctx) ctx.rules m) (done : List Quad)
    (known : ∀ q ∈ done, m q) (step : Step)
    (ok : verify ctx (valuesOf ctx) done step) : m (result step) := by
  cases step with
  | leaf doc q =>
    exact model.1 q (List.mem_map.mpr ⟨(doc,q),of_decide_eq_true ok,rfl⟩)
  | derive id refs bs q =>
    rw [verify] at ok
    cases h : resolve done refs with
    | none => simp [h] at ok
    | some body =>
      rw [h] at ok
      dsimp only at ok
      obtain ⟨r,hr,test⟩ := List.any_eq_true.mp ok
      simp only [matchesRule,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
        decide_eq_true_eq] at test
      obtain ⟨⟨_,inside⟩,inst⟩ := test
      exact model.2 r hr (environment r bs) ⟨inside,fun x hx => by simp [environment,hx]⟩
        body q inst (fun f hf => known f (premises h hf))

private theorem replay_sound (ctx : Context) (target : Quad) (m : Relation)
    (model : Satisfies (seed ctx) ctx.rules m) (done : List Quad)
    (known : ∀ q ∈ done, m q) (steps : List Step)
    (ok : replay ctx (valuesOf ctx) target done steps) : m target := by
  induction steps generalizing done with
  | nil => exact known target (List.mem_of_getLast? (of_decide_eq_true ok))
  | cons step rest ih =>
    obtain ⟨yes,later⟩ := Bool.and_eq_true _ _ |>.mp ok
    apply ih _ _ later
    intro q h
    rcases List.mem_append.mp h with old | last
    · exact known q old
    · rw [List.mem_singleton.mp last]
      exact step_sound ctx m model done known step yes

/-- Acceptance is scoped to a nonempty external identity, valid rules and
the requested step budget. Digest computation itself is outside the model. -/
theorem accepted_scope (ctx : Context) (target : Quad) (cert : Certificate) (limit : Nat)
    (ok : check ctx target cert limit = .accepted) :
    ctx.digest.isEmpty = false ∧ ctx.digest = cert.digest ∧ valid ctx.rules = true ∧
      0 < cert.steps.length ∧ cert.steps.length ≤ limit := by
  unfold check at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  have nonempty : cert.steps ≠ [] := by
    intro empty
    simp [empty,replay] at *
  simp_all [List.length_pos_iff]
  grind

/-- Acceptance implies the requested fact in every model of the trusted
input. This does not assert global consistency or completeness. -/
theorem accepted_entails (ctx : Context) (target : Quad) (cert : Certificate) (limit : Nat)
    (ok : check ctx target cert limit = .accepted) :
    consequence (seed ctx) ctx.rules target := by
  unfold check at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok
  · next h => exact fun m model => replay_sound ctx target m model [] (by simp) cert.steps h
  · contradiction

theorem accepted_in_build (ctx : Context) (target : Quad) (cert : Certificate) (limit : Nat)
    (facts : List Quad) (built : build (seed ctx) ctx.rules = some facts)
    (ok : check ctx target cert limit = .accepted) : target ∈ facts :=
  ((build_exact _ _ _ built).2 target).mpr (accepted_entails ctx target cert limit ok)

/-- An indexed trace obligation, independent of the replay loop. Each
premise position k names the actual earlier step j in the submitted list.
The same fact may be referenced more than once. -/
def Justified (ctx : Context) (steps : List Step) (i : Nat) : Step → Prop
  | .leaf doc q => (doc,q) ∈ ctx.sources
  | .derive id refs bs q =>
    ∃ r ∈ ctx.rules, r.id = id ∧ (bs.map Prod.fst).Nodup ∧
      (∀ x, x ∈ bs.map Prod.fst ↔ x ∈ vars r) ∧
      Assignment (domain (seed ctx) ctx.rules) (vars r) (environment r bs) ∧
      ∃ body, instantiate r (environment r bs) = some ⟨body,some q⟩ ∧
        body.length = refs.length ∧
        ∀ k j : Nat, refs[k]? = some j → j < i ∧ body[k]? = steps[j]?.map result

private theorem positions {done body : List Quad} {refs : List Nat}
    (ok : resolve done refs = some body) :
    body.length = refs.length ∧
    ∀ k j : Nat, refs[k]? = some j → j < done.length ∧ body[k]? = done[j]? := by
  induction refs generalizing body with
  | nil => simp [resolve] at ok; subst body; simp
  | cons i is ih =>
    cases hi : done[i]? with
    | none => simp [resolve,hi] at ok
    | some q =>
      cases h : resolve done is with
      | none => simp [resolve,hi,h] at ok
      | some tail =>
        simp [resolve,hi,h] at ok
        subst body
        obtain ⟨len,earlier⟩ := ih h
        refine ⟨by simp [len],?_⟩
        rintro (_ | k) j atIndex
        · simp at atIndex
          subst j
          exact ⟨(List.getElem?_eq_some_iff.mp hi).choose,hi.symm⟩
        · exact earlier k j atIndex

private theorem verified_at (ctx : Context) (steps : List Step) (i : Nat) (step : Step)
    (ok : verify ctx (valuesOf ctx) ((steps.take i).map result) step) : Justified ctx steps i step := by
  cases step with
  | leaf => rw [Justified]; exact of_decide_eq_true ok
  | derive id refs bs q =>
    rw [verify] at ok
    cases h : resolve ((steps.take i).map result) refs with
    | none => rw [h] at ok; contradiction
    | some body =>
      rw [h] at ok
      dsimp only at ok
      obtain ⟨r,hr,test⟩ := List.any_eq_true.mp ok
      simp only [matchesRule,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem,
        beq_iff_eq,decide_eq_true_eq] at test
      obtain ⟨⟨⟨⟨⟨rid,nd⟩,sub⟩,sup⟩,inside⟩,inst⟩ := test
      obtain ⟨len,earlier⟩ := positions h
      refine ⟨r,hr,rid,nd,fun x => ⟨sub x,sup x⟩,
        ⟨inside,fun x hx => by simp [environment,hx]⟩,body,inst,len,?_⟩
      intro k j index
      obtain ⟨lt,eq⟩ := earlier k j index
      rw [List.length_map,List.length_take] at lt
      have before : j < i := by omega
      exact ⟨before,by simpa only [List.getElem?_map,List.getElem?_take,ite_eq_left before] using eq⟩

private theorem trace_aux (ctx : Context) (target : Quad) (done : List Quad)
    (known : ∀ q ∈ done, consequence (seed ctx) ctx.rules q) (steps : List Step)
    (ok : replay ctx (valuesOf ctx) target done steps) :
    (done ++ steps.map result).getLast? = some target ∧
    ∀ (i : Nat) (step : Step), steps[i]? = some step →
      verify ctx (valuesOf ctx) (done ++ (steps.take i).map result) step ∧
      consequence (seed ctx) ctx.rules (result step) := by
  induction steps generalizing done with
  | nil => exact ⟨by simpa using (of_decide_eq_true ok : done.getLast? = some target),by simp⟩
  | cons s rest ih =>
    obtain ⟨yes,later⟩ := Bool.and_eq_true _ _ |>.mp ok
    have sound : consequence (seed ctx) ctx.rules (result s) :=
      fun m model => step_sound ctx m model done (fun q h => known q h m model) s yes
    have more : ∀ q ∈ done ++ [result s], consequence (seed ctx) ctx.rules q := by
      intro q h
      rcases List.mem_append.mp h with old | last
      · exact known q old
      · rwa [List.mem_singleton.mp last]
    obtain ⟨goal,checked⟩ := ih _ more later
    refine ⟨by simpa only [List.append_assoc,List.singleton_append,List.map_cons] using goal,?_⟩
    rintro (_ | i) step index
    · simp at index
      subst step
      exact ⟨by simpa using yes,sound⟩
    · simpa only [List.append_assoc,List.singleton_append,List.take_succ_cons,List.map_cons]
        using checked i step index

/-- Every submitted step, including unused branches, has a valid local
justification and follows from the trusted facts and rules. This typed
contract assumes the inputs after byte decoding and digest computation. -/
theorem accepted_trace (ctx : Context) (target : Quad) (cert : Certificate) (limit : Nat)
    (ok : check ctx target cert limit = .accepted) :
    cert.steps.getLast?.map result = some target ∧
    ∀ (i : Nat) (step : Step), cert.steps[i]? = some step → Justified ctx cert.steps i step ∧
      consequence (seed ctx) ctx.rules (result step) := by
  unfold check at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  next h =>
    obtain ⟨goal,checked⟩ := trace_aux ctx target [] (by simp) cert.steps h
    refine ⟨by simpa using goal,?_⟩
    intro i step index
    obtain ⟨yes,sound⟩ := checked i step index
    exact ⟨verified_at ctx cert.steps i step yes,sound⟩

end RDF.Replay
