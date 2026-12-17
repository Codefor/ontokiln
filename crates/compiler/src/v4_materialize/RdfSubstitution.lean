import crates.compiler.src.v4_materialize.Datalog

/-! Active-domain lemmas for the refinement. This side has no knowledge of
integer codes, slot order or evaluation order. -/
namespace RDF.Datalog

def Inside (d : List Value) (q : Quad) : Prop :=
  let t := flatten q
  t.graph ∈ d ∧ some t.subject ∈ d ∧ some t.predicate ∈ d ∧ some t.object ∈ d

def Body (r : Rule) (σ : Env) (b : List Quad) : Prop :=
  r.body.mapM (subst σ) = some b

def Pass (r : Rule) (σ : Env) : Prop :=
  ∀ f ∈ r.filters, holds f.2 (σ f.1) = true

theorem instance_iff (r : Rule) (σ : Env) (b : List Quad) (q : Option Quad) :
    instantiate r σ = some ⟨b, q⟩ ↔ Pass r σ ∧ Body r σ b ∧ subst σ r.head = q := by
  simp [instantiate, Pass, Body, List.all_eq_true, Option.bind_eq_some_iff, guard]
  grind

theorem subst_iff (σ : Env) (a : Atom) (q : Quad) :
    subst σ a = some q ↔
      read σ a.graph = (flatten q).graph ∧ read σ a.s = some (flatten q).subject ∧
      read σ a.p = some (flatten q).predicate ∧ read σ a.o = some (flatten q).object := by
  simp [subst, Option.bind_eq_some_iff, check_exact, flatten]
  grind

theorem none_mem (seed : List Quad) (rs : List Rule) : none ∈ domain seed rs := by
  simp [domain]

theorem seed_inside {seed : List Quad} (rs : List Rule) {q : Quad} (hq : q ∈ seed) :
    Inside (domain seed rs) q := by
  have keep (v : Value) (hv : v ∈ [(flatten q).graph, some (flatten q).subject,
      some (flatten q).predicate, some (flatten q).object]) : v ∈ domain seed rs :=
    (mem_distinct _ _).mpr (List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_flatMap.mpr ⟨q, hq, hv⟩)))
  exact ⟨keep _ (by simp), keep _ (by simp), keep _ (by simp), keep _ (by simp)⟩

theorem fixed_inside (seed : List Quad) {rs : List Rule} {r : Rule} (hr : r ∈ rs)
    {a : Atom} (ha : a ∈ r.head :: r.body) {v : Value} (hv : .fixed v ∈ cells a) :
    v ∈ domain seed rs := by
  unfold domain
  apply (mem_distinct _ _).mpr
  apply List.mem_cons_of_mem
  exact List.mem_append_right _ (List.mem_filterMap.mpr
    ⟨.fixed v, List.mem_flatMap.mpr ⟨r, hr, List.mem_flatMap.mpr ⟨a, ha, hv⟩⟩, rfl⟩)

theorem body_vars {r : Rule} {a : Atom} (ha : a ∈ r.body) : names a ⊆ vars r :=
  fun _ h => (mem_distinct _ _).mpr (List.mem_flatMap.mpr ⟨a, ha, h⟩)

theorem safe_rule {rs : List Rule} (ok : valid rs) {r : Rule} (hr : r ∈ rs) :
    r.body ≠ [] ∧ names r.head ⊆ vars r ∧ ∀ f ∈ r.filters, f.1 ∈ vars r := by
  have h := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp ok).1 r hr
  simp only [validRule, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨by simpa using h.1.1.1.1.2, fun x hx => h.1.2 x hx, h.2⟩

theorem reads_inside {seed : List Quad} {rs : List Rule} {r : Rule} (hr : r ∈ rs)
    {σ : Env} (hs : Assignment (domain seed rs) (vars r) σ) {a : Atom}
    (ha : a ∈ r.head :: r.body) (c : Cell) (hc : c ∈ cells a) :
    read σ c ∈ domain seed rs := by
  cases c with
  | fixed => exact fixed_inside seed hr ha hc
  | var x =>
    by_cases hx : x ∈ vars r
    · exact hs.1 x hx
    · simpa [read, hs.2 x hx] using none_mem seed rs

theorem consequence_inside {seed : List Quad} {rs : List Rule} {q : Quad}
    (hq : consequence seed rs q) : Inside (domain seed rs) q := by
  apply hq (Inside (domain seed rs))
  refine ⟨fun _ h => seed_inside rs h, ?_⟩
  intro r hr σ hs b t hi _
  have eq := (subst_iff _ _ _).mp ((instance_iff _ _ _ _).mp hi).2.2
  unfold Inside
  dsimp only
  rw [← eq.1, ← eq.2.1, ← eq.2.2.1, ← eq.2.2.2]
  have each := reads_inside hr hs (a := r.head) List.mem_cons_self
  exact ⟨each _ (by simp [cells]), each _ (by simp [cells]),
    each _ (by simp [cells]), each _ (by simp [cells])⟩

theorem consequence_model (seed : List Quad) (rs : List Rule) :
    Satisfies seed rs (consequence seed rs) :=
  ⟨fun q h _ m => m.1 q h, fun r hr σ hσ b q hi body m model =>
    model.2 r hr σ hσ b q hi (fun x h => body x h m model)⟩

end RDF.Datalog
