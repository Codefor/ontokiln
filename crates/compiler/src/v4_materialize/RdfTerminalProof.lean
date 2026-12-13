import crates.compiler.src.v4_materialize.RdfGroundProof

/-! Completion of a matched body. A rejected filter skips a rule even when
the substituted head would be illegal. Bound DEFAULT is handled separately
from unbound slots and resources. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RuleBinding.Source (Slots envOf coordinates valueOf)
open RDF.Datalog
namespace RdfRefinement

open MaterializationFilters (Outcome Satisfied tagOf Holds)
open RuleHead (GraphPlacement KindValid defaultGraph)

variable {tags : Slice U8} {code : Code} {slot : Index}
  {r : Rule} {p : Program} {rs : List Rule} {seed known : List RDF.Quad}
  {σ : Env} {env : Register}

variable {last : Slots}

private theorem outcome_bound {fs : List MaterializationFilters.Entry}
    (bound : ∀ f ∈ fs, ∃ v, envOf last f.2 = some v)
    (h : Outcome last tags fs .Unbound) : False := by
  induction fs with
  | nil => cases h
  | cons f rest ih =>
    cases h with
    | unbound absent =>
      obtain ⟨v,hv⟩ := bound f List.mem_cons_self
      rw [hv] at absent
      contradiction
    | pass _ tail => exact ih (fun g hg => bound g (List.mem_cons_of_mem _ hg)) tail

private theorem filters_ok (law : Codec (domain seed rs) tags code) (ok : valid rs)
    (hr : r ∈ rs) (l : Layout code slot r p) (hs : Assignment (domain seed rs) (vars r) σ)
    (ag : Agrees code slot r σ (envOf last)) :
    (∀ f ∈ p.filters.val, ∃ v, envOf last f.2 = some v) ∧
    ((∀ f ∈ p.filters.val, Satisfied last tags f) ↔ Pass r σ) := by
  have safe := (safe_rule ok hr).2.2
  rw [l.checks]
  constructor
  · intro f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    exact ⟨_,ag _ (safe x hx)⟩
  · rw [List.forall_mem_map, Pass]
    refine forall_congr' fun f => forall_congr' fun h => ?_
    simp [Satisfied, entry, ag _ (safe f h)]
    exact law.typed _ (hs.1 _ (safe f h)) _

private theorem head_valid (σ : Env) (a : Atom) :
    (∃ q, subst σ a = some q) ↔ read σ a.s ≠ none ∧ read σ a.p ≠ none ∧
    read σ a.o ≠ none ∧ holds .resource (read σ a.s) ∧ holds .iri (read σ a.p) ∧
      (read σ a.graph = none ∨ holds .resource (read σ a.graph)) := by
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨g,s,p,o⟩ := (subst_iff _ _ _).mp h
    rw [g,s,p,o]
    cases e : q.graph <;> simp [RDF.flatten, e, holds]
  · rintro ⟨_,_,o,s,p,g⟩
    have res {v : Value} (h : holds .resource v) : ∃ x, v = some (.resource x) := by
      match v with
      | some (.resource x) => exact ⟨x,rfl⟩
      | _ => simp [holds] at h; grind
    have iri {v : Value} (h : holds .iri v) : ∃ x, v = some (.resource (.iri x)) := by
      match v with
      | some (.resource (.iri x)) => exact ⟨x,rfl⟩
      | _ => simp [holds] at h; grind
    obtain ⟨subject,hs⟩ := res s
    obtain ⟨pred,hp⟩ := iri p
    obtain ⟨obj,ho⟩ := Option.ne_none_iff_exists'.mp o
    rcases g with absent | graph
    · exact ⟨⟨none,⟨subject,pred,obj⟩⟩,(subst_iff _ _ _).mpr ⟨absent,hs,hp,ho⟩⟩
    · obtain ⟨node,hg⟩ := res graph
      exact ⟨⟨some node,⟨subject,pred,obj⟩⟩,(subst_iff _ _ _).mpr ⟨hg,hs,hp,ho⟩⟩

private theorem placement (law : Codec (domain seed rs) tags code)
    (hr : r ∈ rs) (hs : Assignment (domain seed rs) (vars r) σ) :
    let id := fun c => code (read σ c)
    (GraphPlacement (id r.head.s) (id r.head.p) (id r.head.o) ∧
      KindValid tags (id r.head.graph) (id r.head.s) (id r.head.p)) ↔
      ∃ q, subst σ r.head = some q := by
  have inside := reads_inside hr hs (a := r.head) List.mem_cons_self
  have deflt (v : Value) (h : v ∈ domain seed rs) : code v = defaultGraph ↔ v = none := by
    rw [← law.sentinel]
    exact ⟨law.inject _ h _ (none_mem _ _), congrArg code⟩
  have iri (v : Value) (h : v ∈ domain seed rs) :
      tagOf tags (code v) = 73#u8 ↔ holds .iri v := by
    rw [UScalar.eq_equiv]
    exact law.typed _ h .iri
  have resource (v : Value) (h : v ∈ domain seed rs) :
      Holds .resource (tagOf tags (code v)).val ↔ holds .resource v := law.typed _ h .resource
  have g := inside r.head.graph (by simp [cells])
  have s := inside r.head.s (by simp [cells])
  have p := inside r.head.p (by simp [cells])
  have o := inside r.head.o (by simp [cells])
  dsimp only [GraphPlacement, KindValid, Ne]
  rw [head_valid, deflt _ g, deflt _ s, deflt _ p, deflt _ o, iri _ p, resource _ s, resource _ g]
  tauto

theorem completion (law : Codec (domain seed rs) tags code) (ok : valid rs)
    (hr : r ∈ rs) (l : Layout code slot r p) (hs : Assignment (domain seed rs) (vars r) σ)
    (ag : Agrees code slot r σ (envOf last)) {decision : head.Decision}
    (h : RuleHead.Completed p.head p.filters.val last tags decision) :
    (∀ row, decision = .Emit row ↔ Pass r σ ∧ ∃ q, subst σ r.head = some q ∧ encode code q = row) ∧
    (RuleJoin.statusOf decision ≠ .Done ↔ Pass r σ ∧ subst σ r.head = none) := by
  obtain ⟨bound, passed⟩ := filters_ok law ok hr l hs ag
  have value (c : Cell) (hc : c ∈ cells r.head) :
      valueOf last (cell code slot c) = some (code (read σ c)) := by
    cases c with
    | fixed => rfl
    | var x =>
      exact ag x ((safe_rule ok hr).2.1 (List.mem_filterMap.mpr ⟨.var x,hc,rfl⟩))
  have accept {d} (out : Outcome last tags p.filters.val d) :=
    (MaterializationFilters.accepts_exactly last tags out).trans passed
  have place := placement law hr hs
  dsimp only at place
  rw [l.head] at h
  cases decision with
  | UnboundFilter => exact (outcome_bound bound h).elim
  | Skip =>
    have no : ¬ Pass r σ := fun yes => by cases (accept (d := .Reject) h).mpr yes
    simp [RuleJoin.statusOf, no]
  | UnboundHead | DefaultInTerm | InvalidKind | Emit =>
    simp only [RuleHead.Completed, patternOf, RuleBinding.Source.atCell,
      Aeneas.Std.Array.make_val, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some, value _ (by simp [cells] : r.head.graph ∈ cells r.head),
      value _ (by simp [cells] : r.head.s ∈ cells r.head),
      value _ (by simp [cells] : r.head.p ∈ cells r.head),
      value _ (by simp [cells] : r.head.o ∈ cells r.head),
      RuleHead.HeadOutcome, Option.some.injEq, reduceCtorEq, or_self] at h
    have pass := (accept h.1).mp rfl
    first
    | exact h.2.elim
    | obtain ⟨_,_,_,_,rfl,rfl,rfl,rfl,fact⟩ := h.2
      first
      | have no : subst σ r.head = none := by
          cases eq : subst σ r.head with
          | none => rfl
          | some q =>
            have valid := place.mpr ⟨q,eq⟩
            exact False.elim (by tauto)
        simp [RuleJoin.statusOf, pass, no]
      | obtain ⟨q, eq⟩ := place.mp ⟨fact.1, fact.2.1⟩
        rename_i row
        have same : row = encode code q := by
          apply Aeneas.Std.Array.ext
          obtain ⟨g,s,pred,o⟩ := (subst_iff _ _ _).mp eq
          simpa only [g,s,pred,o,encode,Aeneas.Std.Array.make_val] using fact.2.2
        simp [RuleJoin.statusOf, pass, eq, same]

end RdfRefinement
