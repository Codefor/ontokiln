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

def matchesRule (ctx : Context) (id : String) (bs : List (String × Value))
    (body : List Quad) (q : Quad) (r : Rule) : Bool :=
  let ns := bs.map Prod.fst
  let σ := environment r bs
  r.id == id && decide ns.Nodup && ns.all (vars r).contains &&
    (vars r).all ns.contains && (vars r).all (fun x => (domain (seed ctx) ctx.rules).contains (σ x)) &&
    decide (instantiate r σ = some ⟨body,some q⟩)

def resolve (done : List Quad) : List Nat → Option (List Quad)
  | [] => some []
  | i :: is => do return (← done[i]?) :: (← resolve done is)

def verify (ctx : Context) (done : List Quad) : Step → Bool
  | .leaf doc q => decide ((doc,q) ∈ ctx.sources)
  | .derive id refs bs q =>
    match resolve done refs with
    | none => false
    | some body => ctx.rules.any (matchesRule ctx id bs body q)

/-- Check unused steps too, and require the last fact to be the requested goal. -/
def replay (ctx : Context) (target : Quad) (done : List Quad) : List Step → Bool
  | [] => decide (done.getLast? = some target)
  | step :: rest => verify ctx done step && replay ctx target (done ++ [result step]) rest

def check (ctx : Context) (target : Quad) (cert : Certificate) (limit : Nat) : Verdict :=
  if cert.steps.length > limit then .exhausted
  else if !valid ctx.rules then .unsupported
  else if ctx.digest.isEmpty || ctx.digest != cert.digest then .invalid
  else if replay ctx target [] cert.steps then .accepted else .invalid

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
    (known : ∀ q ∈ done, m q) (step : Step) (ok : verify ctx done step) : m (result step) := by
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
    (known : ∀ q ∈ done, m q) (steps : List Step) (ok : replay ctx target done steps) : m target := by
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

end RDF.Replay
