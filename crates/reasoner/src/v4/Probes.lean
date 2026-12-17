import crates.reasoner.src.v4.Algebra

/-! SPARQL 1.1 §18. A compatible join may look up the right pattern
using values already bound on the left. Only use the specialized pattern
to fetch candidates. The original variables still determine the answer. -/
namespace RDF.Algebra

def resolve (left : Row) : Slot → Slot
  | .fixed t => .fixed t
  | .var x => match left.lookup x with
    | some t => .fixed t
    | none => .var x

def specialize (left : Row) (pat : Pattern) : Pattern :=
  ⟨pat.graph.map (resolve left), resolve left pat.s, resolve left pat.p, resolve left pat.o⟩

/-- Keep an overlay row in preference to a coinciding default-graph row.
Repeated request facts alone must not multiply answers. -/
def overlayRows (base extra : List Triple) (pat : Pattern) :=
  (base.filter fun t => decide (t ∉ extra)) ++ (distinct extra).filter (acceptsTriple pat)

def probe (d : Data) (left : Row) (pat : Pattern) : Bag :=
  let k := specialize left pat
  match pat.graph with
  | none => pairs left ((d.graph.filter (acceptsTriple k)).filterMap (matchTriple pat []))
  | some g => pairs left ((d.named.filter (acceptsNamed k (resolve left g))).filterMap (matchNamed pat g))

def nested (d : Data) (ps : List Pattern) (initial : Bag) : Bag :=
  ps.foldl (fun acc pat => acc.flatMap fun row => probe d row pat) initial

/-- A request can repeat a fact. Its set iterator must visit every supplied
fact once, may choose any order, and must not invent a fact. -/
def Enumeration (supplied order : List Triple) : Prop :=
  order.Nodup ∧ supplied ⊆ order ∧ order ⊆ supplied

theorem enumeration_iff (supplied order : List Triple) :
    Enumeration supplied order ↔ order.Perm (distinct supplied) := by
  constructor
  · rintro ⟨nd, allRows, onlyRows⟩
    exact (List.perm_ext_iff_of_nodup nd (distinct_nodup _)).mpr
      (fun x => Iff.trans ⟨fun h => onlyRows h, fun h => allRows h⟩ (mem_distinct x supplied).symm)
  · intro h
    exact ⟨h.nodup_iff.mpr (distinct_nodup _),
      fun {_} m => h.symm.subset ((mem_distinct _ _).mpr m),
      fun {_} m => (mem_distinct _ _).mp (h.subset m)⟩

private theorem lookup_mem {x : String} {t : Term} {row : Row} (h : row.lookup x = some t) :
    (x,t) ∈ row := by
  obtain ⟨l, r, eq, _⟩ := List.lookup_eq_some_iff.mp h
  simp [eq]

private theorem resolved {start out left : Row} {s : Slot} {t : Term}
    (ok : unify start s t = some out) (fits : compatible left out) :
    compatible left start ∧ accepts (resolve left s) t := by
  have from_var (x : String) (mem : (x,t) ∈ out) : accepts (resolve left (.var x)) t := by
    cases h : left.lookup x with
    | none => simp [accepts, resolve, h]
    | some u =>
      have same : u = t := (compatible_iff _ _).mp fits (x,u) (lookup_mem h) _ mem rfl
      simp [accepts, resolve, h, same]
  cases s with
  | fixed u =>
    simp only [unify] at ok
    split at ok <;> simp_all [resolve, accepts]
  | var x =>
    cases hs : start.lookup x with
    | none =>
      simp [unify, hs] at ok
      subst out
      exact ⟨(compatible_iff _ _).mpr fun a ha b hb =>
        (compatible_iff _ _).mp fits a ha b (List.mem_cons_of_mem _ hb), from_var x (by simp)⟩
    | some u =>
      simp only [unify, hs] at ok
      by_cases same : u = t
      · subst u
        simp at ok
        subst out
        exact ⟨fits, from_var x (lookup_mem hs)⟩
      · simp [same] at ok

private theorem triple_resolved {start out left : Row} {pat : Pattern} {t : Triple}
    (ok : matchTriple pat start t = some out) (fits : compatible left out) :
    compatible left start ∧ acceptsTriple (specialize left pat) t := by
  obtain ⟨_, a, rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, b, c⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨h, ho⟩ := resolved c fits
  obtain ⟨h, hp⟩ := resolved b h
  obtain ⟨h, hs⟩ := resolved a h
  exact ⟨h, by simp [acceptsTriple, specialize, hs, hp, ho]⟩

private theorem prune {α : Type} (xs : List α) (left : Row) (keep : α → Bool)
    (f : α → Option Row)
    (safe : ∀ x r, f x = some r → compatible left r → keep x) :
    pairs left ((xs.filter keep).filterMap f) = pairs left (xs.filterMap f) := by
  unfold pairs
  rw [List.filter_filterMap, List.filter_filterMap, List.filterMap_filter]
  apply congrArg (List.map _)
  apply congrArg (fun (f : α → Option Row) => xs.filterMap f)
  funext x
  cases h : f x with
  | none => simp
  | some row =>
    by_cases compatibleRow : compatible left row
    · simp [safe x row h compatibleRow]
    · cases keep x <;> simp [Option.filter, compatibleRow]

theorem probe_exact (d : Data) (left : Row) (pat : Pattern) :
    probe d left pat = pairs left (scan d pat) := by
  unfold probe scan
  dsimp only
  cases pat.graph with
  | none => exact prune _ _ _ _ (fun _ _ ok fits => (triple_resolved ok fits).2)
  | some g =>
    apply prune _ _ _ (matchNamed pat g)
    intro x r ok fits
    obtain ⟨_,a,b⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨fits', triple⟩ := triple_resolved b fits
    simp only [acceptsNamed, (resolved a fits').2, triple, Bool.and_true]

theorem nested_exact (d : Data) (ps : List Pattern) (initial : Bag) :
    nested d ps initial = bgp d ps initial := by
  simp only [nested, probe_exact, bgp, join]

theorem overlay_exact {base : List Triple} (nd : base.Nodup) (extra : List Triple) (p : Pattern) :
    (overlayRows (base.filter (acceptsTriple p)) extra p).Perm
      ((distinct (base ++ extra)).filter (acceptsTriple p)) := by
  apply (List.perm_ext_iff_of_nodup _ ((distinct_nodup _).filter _)).mpr
  · intro t
    simp [overlayRows]
    grind
  · refine List.nodup_append.mpr ⟨(nd.filter _).filter _, (distinct_nodup _).filter _, ?_⟩
    intro x hx y hy h
    subst y
    simp at hx hy
    exact hx.2.1 hy.1

end RDF.Algebra
