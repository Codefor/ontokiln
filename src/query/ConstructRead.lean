import src.query.Construct

/-! Observing the result of a fresh invocation through a later BGP.
Transport the data, constants and initial solutions by the same renaming.
For a query independent of this scope, the query itself stays unchanged. -/
namespace RDF.Fresh
open Algebra

def binding (s : String) (f : Nat → Nat) := Prod.map (id : String → String) (term s f)
def row (s : String) (f : Nat → Nat) (r : Row) : Row := r.map (binding s f)

def slot (s : String) (f : Nat → Nat) : Slot → Slot
  | .var k => .var k
  | .fixed t => .fixed (term s f t)

def pattern (s : String) (f : Nat → Nat) (p : Pattern) : Pattern :=
  ⟨p.graph.map (slot s f), slot s f p.s, slot s f p.p, slot s f p.o⟩

def datasetMap (s : String) (f : Nat → Nat) (d : Data) : Data :=
  ⟨d.graph.map (triple s f), d.named.map (Prod.map (resource s f) (triple s f))⟩

variable {s : String} {f g : Nat → Nat}

private theorem lookup (s f) (r : Row) (x : String) :
    (row s f r).lookup x = (r.lookup x).map (term s f) := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    obtain ⟨k,t⟩ := a
    cases h : x == k <;> simp [row, binding, List.lookup, h] at ih ⊢ <;> exact ih

theorem lookup_row (s f) (r : Row) (x : String) :
    (row s f r).lookup x = (r.lookup x).map (term s f) := lookup s f r x

/-- Earlier renamings follow bound variables through later templates.
New labels in the current scope are left alone. -/
theorem resolve_other {scope : String} (apart : scope ≠ s) {part : Derived.Part}
    (fixed : independent s part) (f : Nat → Nat) (r : Row) (i : Nat) :
    (Derived.resolve scope i r part).map (term s f) = Derived.resolve scope i (row s f r) part := by
  cases part with
  | fixed t => exact congrArg some (keep_term fixed f)
  | var k => exact (lookup s f r k).symm
  | fresh k => simp [Derived.resolve, term, resource, apart]

private theorem unify_map (inj : Function.Injective (term s f)) (r : Row) (a : Slot) (t : Term) :
    unify (row s f r) (slot s f a) (term s f t) = (unify r a t).map (row s f) := by
  cases a with
  | fixed u =>
    by_cases h : u = t <;> simp [slot, unify, inj.eq_iff, h]
  | var k =>
    simp only [slot, unify, lookup]
    cases r.lookup k with
    | none => rfl
    | some u => by_cases h : u = t <;> simp [inj.eq_iff, h]

private theorem compatible_map (inj : Function.Injective (term s f)) (l r : Row) :
    compatible (row s f l) (row s f r) = compatible l r := by
  apply Bool.eq_iff_iff.mpr
  simp only [compatible_iff, row, List.forall_mem_map, binding, Prod.map_fst, Prod.map_snd,
    id_eq, inj.eq_iff]

private theorem merge_map (s f) (l r : Row) :
    merge (row s f l) (row s f r) = row s f (merge l r) := by
  unfold merge
  simp only [lookup, Option.isNone_map]
  simp [row, List.filter_map, binding, Function.comp_def]

private theorem join_map (inj : Function.Injective (term s f)) (xs ys : Bag) :
    Algebra.join (xs.map (row s f)) (ys.map (row s f)) = (Algebra.join xs ys).map (row s f) := by
  simp [Algebra.join, pairs, List.flatMap_map, List.map_flatMap, List.filter_map,
    Function.comp_def, compatible_map inj, merge_map]

private theorem match_map (inj : Function.Injective (term s f)) (p : Pattern) (r : Row) (t : Triple) :
    matchTriple (pattern s f p) (row s f r) (triple s f t) =
      (matchTriple p r t).map (row s f) := by
  unfold matchTriple
  change (unify (row s f r) (slot s f p.s) (term s f (.resource t.subject)) >>= fun r₁ =>
    unify r₁ (slot s f p.p) (term s f (.resource (.iri t.predicate))) >>= fun r₂ =>
    unify r₂ (slot s f p.o) (term s f t.object)) = _
  rw [unify_map inj]
  cases unify r p.s (.resource t.subject) with
  | none => rfl
  | some a =>
    simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
    rw [unify_map inj]
    cases unify a p.p (.resource (.iri t.predicate)) with
    | none => rfl
    | some b => exact unify_map inj b _ _

private theorem scan_map (inj : Function.Injective (term s f)) (p : Pattern) (d : Data) :
    scan (datasetMap s f d) (pattern s f p) = (scan d p).map (row s f) := by
  unfold scan
  cases h : p.graph with
  | none =>
    simp only [pattern, h, Option.map_none, datasetMap, List.filterMap_map, List.map_filterMap]
    congr 1
    funext t
    exact match_map inj p [] t
  | some k =>
    simp only [pattern, h, Option.map_some, datasetMap, List.filterMap_map, List.map_filterMap]
    congr 1
    funext pair
    obtain ⟨n,t⟩ := pair
    change (unify (row s f []) (slot s f k) (term s f (.resource n)) >>= fun r =>
        matchTriple (pattern s f p) r (triple s f t)) =
      (unify [] k (.resource n) >>= fun r => matchTriple p r t).map (row s f)
    rw [unify_map inj]
    cases unify [] k (.resource n) with
    | none => rfl
    | some a => exact match_map inj p a t

private theorem project_map (s f) (xs : Bag) (cols : List String) :
    project (xs.map (row s f)) cols = (project xs cols).map (row s f) := by
  unfold project
  rw [List.map_map, List.map_map]
  congr 1
  funext r
  simp only [Function.comp_apply, lookup]
  unfold row
  rw [List.map_filterMap]
  congr 1
  funext key
  cases r.lookup key <;> rfl

theorem distinct_map {α : Type} [DecidableEq α] {u : α → α} (inj : Function.Injective u) (xs : List α) :
    distinct (xs.map u) = (distinct xs).map u := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp [distinct, inj.eq_iff, ih, h]

def namedFree (s : String) (named : List (Resource × Triple)) : Prop :=
  ∀ x ∈ named, outside s x.1 ∧ priorFree s [x.2]

theorem keep_named {named} (free : namedFree s named) (f : Nat → Nat) :
    named.map (Prod.map (resource s f) (triple s f)) = named := by
  refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
  rintro ⟨n,t⟩ m
  obtain ⟨hn,ht⟩ := free _ m
  have eq := keep_prior ht f
  have fixed : resource s f n = n := by
    cases n with
    | iri => rfl
    | blank => simp [outside] at hn; simp [resource,hn]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at eq
  exact Prod.ext fixed eq

theorem observe (inv : Function.LeftInverse g f) (s : String) {d e : Data}
    (plain : (d.graph.map (triple s f)).Perm e.graph)
    (named : (d.named.map (Prod.map (resource s f) (triple s f))).Perm e.named)
    (ps : List Pattern) (xs : Bag) (cols : List String) (unique : Bool) :
    ((select (bgp d ps xs) cols unique).map (row s f)).Perm
      (select (bgp e (ps.map (pattern s f)) (xs.map (row s f))) cols unique) := by
  have back : Function.LeftInverse (term s g) (term s f) := by
    intro t
    exact congrArg Triple.object (inverse inv s ⟨.iri "", "", t⟩)
  have undo : Function.LeftInverse (row s g) (row s f) := by
    intro r
    induction r with
    | nil => rfl
    | cons a r ih =>
      obtain ⟨k,t⟩ := a
      simp [row, binding, back t] at ih ⊢
      exact ih
  have query (start : Bag) :
      bgp (datasetMap s f d) (ps.map (pattern s f)) (start.map (row s f)) =
        (bgp d ps start).map (row s f) := by
    induction ps generalizing start with
    | nil => rfl
    | cons p ps ih =>
      simp only [bgp, List.map_cons, List.foldl_cons, scan_map back.injective,
        join_map back.injective]
      exact ih _
  apply List.Perm.trans _ (answers_perm (d := datasetMap s f d) (e := e) plain named _ _ _ _)
  rw [query]
  cases unique <;> simp [select, project_map, distinct_map undo.injective]

end RDF.Fresh
