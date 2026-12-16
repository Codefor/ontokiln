import src.query.ConstructRead

/-! Independent semantics for dependent CONSTRUCT invocations.
All freshness premises concern the input graph and parsed query syntax.
The arbitrary evaluation orders used by the other side are not an input
to the reference interpreter. -/
namespace RDF.Fresh
open Algebra Derived

def overlay (base : Data) (xs : List Triple) : Data :=
  ⟨distinct (base.graph ++ xs), base.named⟩

def stage (q : Plan) : Asset := fun d => some (facts q d)

def run (base : Data) : List Triple → List Plan → List Triple
  | prior, [] => prior
  | prior, q :: qs => run base (prior ++ facts q (overlay base prior)) qs

def cleanRow (s : String) (r : Row) := ∀ b ∈ r, external s b.2

def cleanSlot (s : String) : Slot → Prop
  | .var _ => True
  | .fixed t => external s t

def cleanPattern (s : String) (p : Pattern) :=
  (∀ g ∈ p.graph, cleanSlot s g) ∧ cleanSlot s p.s ∧ cleanSlot s p.p ∧ cleanSlot s p.o

structure CleanPlan (s : String) (q : Plan) : Prop where
  patterns : ∀ p ∈ q.patterns, cleanPattern s p
  initial : ∀ r ∈ q.initial, cleanRow s r
  constants : ∀ t ∈ q.templates, independent s t.s ∧ independent s t.p ∧ independent s t.o

def cleanData (s : String) (d : Data) := priorFree s d.graph ∧ namedFree s d.named

/-- Every invocation reserves a different, unused scope. Check these
conditions before evaluating any query, including on empty data. -/
def Scoped (base : Data) (prior : List Triple) (qs : List Plan) :=
  (qs.map Plan.scope).Nodup ∧ ∀ s ∈ qs.map Plan.scope,
    cleanData s base ∧ priorFree s prior ∧ ∀ q ∈ qs, CleanPlan s q

variable {s : String} {q : Plan} {qs : List Plan} {base d : Data} {prior : List Triple}

private theorem lookup_clean {r : Row} (h : cleanRow s r) {k t}
    (eq : r.lookup k = some t) : external s t := by
  induction r with
  | nil => cases eq
  | cons a r ih =>
    obtain ⟨x,u⟩ := a
    cases test : k == x <;> simp [List.lookup, test] at eq
    · exact ih (fun b m => h b (List.mem_cons_of_mem _ m)) eq
    · subst u
      exact h _ List.mem_cons_self

private theorem unify_clean {r a t u} (h : cleanRow s r) (ext : external s t)
    (made : unify r a t = some u) : cleanRow s u := by
  unfold unify at made
  split at made
  · split at made <;> simp_all
  · split at made
    · cases made
      exact fun b m => (List.mem_cons.mp m).elim (fun eq => eq ▸ ext) (h b)
    · split at made <;> simp_all

private theorem match_clean {r p t u} (h : cleanRow s r)
    (ext : outside s (Triple.subject t) ∧ external s t.object)
    (made : matchTriple p r t = some u) : cleanRow s u := by
  simp only [matchTriple, Option.bind_eq_bind, Option.bind_eq_some_iff] at made
  obtain ⟨a,x,b,y,z⟩ := made
  exact unify_clean (unify_clean (unify_clean (t := .resource t.subject) h ext.1 x) (t := .resource (.iri t.predicate)) trivial y) ext.2 z

private theorem scan_clean (hd : cleanData s d) (p : Pattern) {r} (mem : r ∈ scan d p) :
    cleanRow s r := by
  have empty : cleanRow s [] := by simp [cleanRow]
  unfold scan at mem
  split at mem
  · obtain ⟨t,m,h⟩ := List.mem_filterMap.mp mem
    exact match_clean empty (hd.1 t m) h
  · obtain ⟨x,m,h⟩ := List.mem_filterMap.mp mem
    obtain ⟨n,t⟩ := hd.2 x m
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨a,y,z⟩ := h
    exact match_clean (unify_clean (t := .resource x.1) empty n y) (t _ List.mem_cons_self) z

private theorem bgp_clean (hd : cleanData s d) (ps : List Pattern) (xs : Bag)
    (init : ∀ r ∈ xs, cleanRow s r) : ∀ r ∈ bgp d ps xs, cleanRow s r := by
  induction ps generalizing xs with
  | nil => exact init
  | cons p ps ih =>
    apply ih
    intro r m
    obtain ⟨l,ml,u,mu,_,rfl⟩ := (join_exact _ _ _).mp m
    intro b mb
    exact (List.mem_append.mp mb).elim (init l ml b)
      (fun z => scan_clean hd p mu b (List.mem_filter.mp z).1)

theorem available (hd : cleanData s d) (hq : CleanPlan s q) :
    Available s q.templates (solutions q d) := by
  refine ⟨hq.constants, ?_⟩
  intro r mem k t eq
  have projected : r ∈ project (bgp d q.patterns q.initial) q.columns := by
    unfold solutions select at mem
    split at mem
    · exact (mem_distinct _ _).mp mem
    · exact mem
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp projected
  apply lookup_clean _ eq
  intro b mb
  obtain ⟨x,_,a⟩ := List.mem_filterMap.mp mb
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp a
  exact lookup_clean (bgp_clean hd _ _ hq.initial u mu) hv

private theorem keep_free {scope : String} (apart : scope ≠ s) {r : Row}
    (bound : ∀ key t, r.lookup key = some t → external s t)
    {part : Part} (fixed : independent s part) (i : Nat) {t}
    (found : Derived.resolve scope i r part = some t) : external s t := by
  cases part with
  | var k => exact bound k t found
  | fresh k => cases found; exact apart
  | fixed v => cases found; exact fixed

private theorem facts_free (hd : cleanData s d) (hq : CleanPlan s q) (apart : q.scope ≠ s) :
    priorFree s (facts q d) := by
  have ok := available hd hq
  intro t m
  obtain ⟨⟨r,i⟩,mem,hit⟩ := List.mem_flatMap.mp m
  have mr : r ∈ solutions q d := by
    have h := List.mem_map_of_mem (f := Prod.fst) mem
    simpa using h
  obtain ⟨p,mp,eq⟩ := List.mem_filterMap.mp hit
  simp only [statement, Option.bind_eq_bind, Option.bind_eq_some_iff] at eq
  obtain ⟨a,ha,b,_,c,hc,u,check',hu⟩ := eq
  cases hu
  have typed := (check_exact _ _).mp check'
  cases u
  simp [flatten] at typed
  obtain ⟨_,rfl,_,rfl⟩ := typed
  have fixed := hq.constants p mp
  exact ⟨keep_free apart (ok.2 r mr) fixed.1 i ha, keep_free apart (ok.2 r mr) fixed.2.2 i hc⟩

private theorem overlay_clean (hd : cleanData s base) (hp : priorFree s prior) :
    cleanData s (overlay base prior) := by
  refine ⟨?_,hd.2⟩
  intro t m
  exact (List.mem_append.mp ((mem_distinct _ _).mp m)).elim (hd.1 t) (hp t)

theorem current (safe : Scoped base prior (q :: qs)) :
    cleanData q.scope base ∧ priorFree q.scope prior ∧
    Available q.scope q.templates (solutions q (overlay base prior)) := by
  obtain ⟨d,hp,hq⟩ := safe.2 q.scope List.mem_cons_self
  exact ⟨d,hp,available (overlay_clean d hp) (hq q List.mem_cons_self)⟩

theorem later (safe : Scoped base prior (q :: qs)) :
    Scoped base (prior ++ facts q (overlay base prior)) qs := by
  obtain ⟨apart,nodup⟩ := List.nodup_cons.mp safe.1
  refine ⟨nodup,?_⟩
  intro s ms
  obtain ⟨d,hp,hq⟩ := safe.2 s (List.mem_cons_of_mem _ ms)
  have diff : q.scope ≠ s := fun eq => apart (eq.symm ▸ ms)
  refine ⟨d,?_,fun p m => hq p (List.mem_cons_of_mem _ m)⟩
  have made := facts_free (overlay_clean d hp) (hq q List.mem_cons_self) diff
  intro t m
  exact (List.mem_append.mp m).elim (hp t) (made t)

end RDF.Fresh
