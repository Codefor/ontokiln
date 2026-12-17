import crates.reasoner.src.v4.GraphProof

/-! Q4. Push fixed RDF terms into the captured Pack iterators, then
unify remaining variables. Dictionary lookup is modelled by first occurrence
in the delivered table. No overlay, external optimizer or iterator scheduling
assumptions are needed to compare the two enumerations. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas
open PackMatching PackMatching.Source RDF.Algebra RDF.Image
open DatasetUnion (spo)
namespace DatasetRoute.Indexed
open Graph (NamedTriple namedPart)

/-- Outer none rejects a foreign term. Only some none is a wildcard. -/
abbrev Key := Option (Option U32)

def encode (tab : Tables) : Slot → Option (ontokiln_reasoner.v4.overlay.Encoded RDF.Term)
  | .var _ => none
  | .fixed t =>
    if h : t ∈ tab.terms ∧ tab.terms.idxOf t < defaultId then
      some (.Stored (U32.ofNatCore (tab.terms.idxOf t) (Nat.lt_trans h.2 (by decide : defaultId < 4294967296))))
    else some (.External t)

def key (tab : Tables) (slot : Slot) : Key :=
  match encode tab slot with
  | none => some none
  | some (.Stored n) => some (some n)
  | some (.External _) => none

def allows (k : Key) (w : Word) : Bool := k.any fun id => permits (id.map word) w

theorem bind_slot (tab : Tables) (slot : Slot) :
    ontokiln_reasoner.v4.delivery.bound (encode tab slot) = .ok (key tab slot) := by
  unfold key
  rcases encode tab slot with _ | (_ | _) <;> rfl

theorem key_exact {tab : Tables} (fit : tab.terms.length < defaultId)
    (slot : Slot) (w : Word) (actual : RDF.Term) (used : actual ∈ tab.terms)
    (atId : w.val = tab.terms.idxOf actual) :
    allows (key tab slot) w = accepts slot actual := by
  cases slot with
  | var => rfl
  | fixed t =>
    by_cases ht : t ∈ tab.terms
    · have lt := Nat.lt_trans (List.idxOf_lt_length_iff.mpr ht) fit
      have eq : tab.terms.idxOf t = tab.terms.idxOf actual ↔ t = actual := by
        constructor
        · intro same
          have a := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ht)
          have b := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr used)
          grind
        · rintro rfl; rfl
      apply Bool.eq_iff_iff.mpr
      simp [key, encode, ht, lt, accepts, allows, permits, Fin.ext_iff,
        word, U32.ofNatCore_val_eq, atId, eq]
    · have ne : t ≠ actual := fun h => ht (h ▸ used)
      simp [key, encode, ht, allows, accepts, ne]

structure Keys where
  s : Key
  p : Key
  o : Key

def keys (tab : Tables) (pat : Pattern) : Keys :=
  ⟨key tab pat.s, key tab pat.p, key tab pat.o⟩

def matchesTriple (k : Keys) (t : DatasetUnion.Triple) :=
  allows k.s t.s && allows k.p t.p && allows k.o t.o

def visibleRows (p : PackV4) (v : matching_kernel.View) :=
  (Storage.ofPack p).model.physical.filter (matchesRow {view := decodeView v})

def readDefault (p : PackV4) (v : matching_kernel.View) (k : Keys) :
    Result (List DatasetUnion.Triple) :=
  match k.s, k.p, k.o with
  | some s, some pred, some o => runUnion p s pred o v
  | _, _, _ => .ok []

def readNamed (p : PackV4) (v : matching_kernel.View) (k : Keys) (g : Key) :
    Result (List (Nat × PackMatching.Quad)) :=
  match k.s, k.p, k.o, g with
  | some s, some pred, some o, some graph => runPack p ⟨s,pred,o,graph,v⟩
  | _, _, _, _ => .ok []

variable {p : PackV4} {v : matching_kernel.View}
  {tab : Tables} {input : List RDF.Occurrence} {closed : List RDF.Quad}

theorem default_keys (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (v : matching_kernel.View) (k : Keys) :
    readDefault p v k ⦃ ts => ts.Nodup ∧ ∀ t, t ∈ ts ↔
      t ∈ (visibleRows p v).map spo ∧ matchesTriple k t ⦄ := by
  rcases k with ⟨_ | s, _ | pred, _ | o⟩ <;>
    simp [readDefault, matchesTriple, allows]
  apply Aeneas.Std.WP.spec_mono (union_after_acceptance p s pred o v accepted)
  rintro ts ⟨unique,mem⟩
  change ∀ t, t ∈ ts ↔ ∃ r ∈ (Storage.ofPack p).model.physical,
    Eligible (decodeQuery ⟨s,pred,o,none,v⟩) r ∧ spo r = t at mem
  have wildcard (w : Word) : permits none w = true := by rfl
  refine ⟨unique, fun t => (mem t).trans ?_⟩
  simp only [visibleRows, List.mem_filter, ← matchesRow_spec,
    decodeQuery, matchesRow, Option.map_none, wildcard, Bool.and_eq_true, spo]
  grind

theorem named_keys (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (v : matching_kernel.View) (k : Keys) (g : Key) :
    readNamed p v k g ⦃ xs => xs.Perm (((visibleRows p v).filter fun r =>
      matchesTriple k (spo r) && allows g r.quad.graph).map observe) ⦄ := by
  rcases k with ⟨_ | s, _ | pred, _ | o⟩ <;> cases g <;>
    simp [readNamed, matchesTriple, allows]
  rename_i graph
  apply Aeneas.Std.WP.spec_mono (matching_after_acceptance p ⟨s,pred,o,graph,v⟩ accepted)
  intro xs order
  apply List.Perm.trans order
  unfold fullScan visibleRows
  rw [List.filter_filter]
  have wildcard (w : Word) : permits none w = true := by rfl
  unfold matchesRow
  simp [decodeQuery, spo, wildcard, Bool.and_assoc]

private theorem coordinates (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    {r : PackMatching.Row} (hr : r ∈ visibleRows p v) (pat : Pattern) (g : Slot) :
    let q := RdfRows.quad (Delivery.dictionary tab) r
    matchesTriple (keys tab pat) (spo r) = acceptsTriple pat q.triple ∧
    ∀ n, q.graph = some n → allows (key tab g) r.quad.graph = accepts g (.resource n) := by
  have mem := (List.mem_filter.mp hr).1
  let q := RdfRows.quad (Delivery.dictionary tab) r
  obtain ⟨h, used⟩ := Delivery.coordinates_for cover stored mem
  change Delivery.columns r = Delivery.fields tab ⟨q, r.asserted, []⟩ at h
  change ∀ t ∈ terms q, t ∈ tab.terms at used
  simp only [Delivery.columns, Delivery.fields, store, RDF.flatten, Prod.mk.injEq] at h
  obtain ⟨hg,hs,hp,ho,_⟩ := h
  have s := key_exact cover.1 pat.s r.quad.subject (.resource q.triple.subject)
    (used _ (by simp [terms,RDF.flatten])) hs
  have pred := key_exact cover.1 pat.p r.quad.predicate (.resource (.iri q.triple.predicate))
    (used _ (by simp [terms,RDF.flatten])) hp
  have o := key_exact cover.1 pat.o r.quad.object q.triple.object
    (used _ (by simp [terms,RDF.flatten])) ho
  refine ⟨by simp only [matchesTriple, keys, spo, s, pred, o, acceptsTriple, q], ?_⟩
  intro n hn
  change q.graph = some n at hn
  rw [hn] at hg
  exact key_exact cover.1 g _ _ (used _ (by simp [terms,RDF.flatten,hn])) hg

def readKeys (tab : Tables) (pat : Pattern) : Result Keys := do
  let s ← ontokiln_reasoner.v4.delivery.bound (encode tab pat.s)
  let pred ← ontokiln_reasoner.v4.delivery.bound (encode tab pat.p)
  let o ← ontokiln_reasoner.v4.delivery.bound (encode tab pat.o)
  .ok ⟨s,pred,o⟩

def runDefault (p : PackV4) (v : matching_kernel.View) (tab : Tables) (pat : Pattern) := do
  let k ← readKeys tab pat
  let ts ← readDefault p v k
  .ok (ts.map (RdfRows.decode (Delivery.dictionary tab)))

def runNamed (p : PackV4) (v : matching_kernel.View) (tab : Tables) (pat : Pattern) (g : Slot) := do
  let k ← readKeys tab pat
  let graph ← ontokiln_reasoner.v4.delivery.bound (encode tab g)
  let xs ← readNamed p v k graph
  Graph.collect (Delivery.dictionary tab) xs

private theorem read_keys (tab : Tables) (pat : Pattern) :
    readKeys tab pat = .ok (keys tab pat) := by simp [readKeys, bind_slot, keys]

def reference (input : List RDF.Occurrence) (closed : List RDF.Quad) (v : matching_kernel.View) :=
  data (input.map Prod.snd) closed (RdfRows.view (decodeView v))

theorem default_decoded (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : matching_kernel.View) (pat : Pattern) :
    readDefault p v (keys tab pat) ⦃ ts =>
      (ts.map (RdfRows.decode (Delivery.dictionary tab))).Perm ((reference input closed v).graph.filter (acceptsTriple pat)) ⦄ := by
  let decode := RdfRows.decode (Delivery.dictionary tab)
  let expected := reference input closed v
  obtain ⟨all, ⟨unique,mem⟩, eq, _⟩ := Aeneas.Std.WP.spec_exists (Aeneas.Std.WP.spec_and
    (default_keys accepted v ⟨some none,some none,some none⟩)
    (rdf_observations p v tab input closed accepted cover stored))
  have full : (all.map decode).Perm expected.graph := by
    apply eq.trans
    apply (List.perm_ext_iff_of_nodup (RDF.union_exact _ _ _).1 (RDF.distinct_nodup _)).mpr
    intro t
    simp
  apply Aeneas.Std.WP.spec_mono (default_keys accepted v (keys tab pat))
  rintro ts ⟨nd, selected⟩
  apply List.Perm.trans _ (full.filter (acceptsTriple pat))
  rw [List.filter_map]
  apply List.Perm.map
  apply (List.perm_ext_iff_of_nodup nd (unique.filter _)).mpr
  intro t
  rw [selected, List.mem_filter, mem]
  have always : matchesTriple ⟨some none,some none,some none⟩ t = true := rfl
  simp only [always, and_true]
  apply and_congr_right
  intro used
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp used
  exact iff_of_eq (congrArg (· = true) (coordinates cover stored hr pat pat.s).1)

theorem default_candidates (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : matching_kernel.View) (pat : Pattern) :
    runDefault p v tab pat ⦃ ts =>
      ts.Perm ((reference input closed v).graph.filter (acceptsTriple pat)) ⦄ := by
  unfold runDefault
  simp [read_keys]
  apply Aeneas.Std.WP.spec_bind (default_decoded accepted cover stored v pat)
  intro ts eq
  rw [Aeneas.Std.WP.spec_ok]
  exact eq

theorem named_candidates (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : matching_kernel.View) (pat : Pattern) (g : Slot) :
    runNamed p v tab pat g ⦃ xs =>
      xs.Perm ((reference input closed v).named.filter (acceptsNamed pat g)) ⦄ := by
  unfold runNamed
  simp [read_keys, bind_slot]
  apply Aeneas.Std.WP.spec_bind (named_keys accepted v (keys tab pat) (key tab g))
  intro xs order
  rw [Graph.collected, Aeneas.Std.WP.spec_ok]
  let d := Delivery.dictionary tab
  apply List.Perm.trans ((order.map (Graph.interpret d)).filterMap namedPart)
  have full := ((Delivery.visible_rows cover stored (decodeView v)).filterMap namedPart).filter
    (acceptsNamed pat g)
  apply List.Perm.trans _ full
  rw [List.map_map, List.filterMap_map, List.filterMap_filter, List.filter_filterMap, List.filterMap_map]
  apply List.Perm.of_eq
  apply List.filterMap_congr
  intro r hr
  obtain ⟨triple,graph⟩ := coordinates cover stored (v := v) hr pat g
  change (if matchesTriple (keys tab pat) (spo r) && allows (key tab g) r.quad.graph then
    namedPart (RdfRows.quad d r) else none) =
      Option.filter (acceptsNamed pat g) (namedPart (RdfRows.quad d r))
  rw [triple]
  cases h : (RdfRows.quad d r).graph with
  | none => simp [namedPart,h]
  | some n => simp [namedPart,h, graph n h, acceptsNamed, Option.filter, Bool.and_comm, d]

/-- The evaluator chooses exactly one stream per pattern. The scan uses
the constants. Unification still enforces repeated variables in every role. -/
def runPattern (p : PackV4) (v : matching_kernel.View) (tab : Tables) (pat : Pattern) :
    Result Bag := do
  match pat.graph with
  | none =>
    let ts ← runDefault p v tab pat
    .ok (ts.filterMap (matchTriple pat []))
  | some g =>
    let ts ← runNamed p v tab pat g
    .ok (ts.filterMap (matchNamed pat g))

theorem pattern_exact (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : matching_kernel.View) (pat : Pattern) :
    runPattern p v tab pat ⦃ rows => rows.Perm (scan (reference input closed v) pat) ⦄ := by
  unfold runPattern scan
  cases pat.graph with
  | none =>
    apply Aeneas.Std.WP.spec_bind (default_candidates accepted cover stored v pat)
    intro ts perm
    rw [Aeneas.Std.WP.spec_ok]
    exact (perm.filterMap (matchTriple pat [])).trans (List.Perm.of_eq (default_filter _ _))
  | some g =>
    apply Aeneas.Std.WP.spec_bind (named_candidates accepted cover stored v pat g)
    intro ts perm
    rw [Aeneas.Std.WP.spec_ok]
    exact (perm.filterMap (matchNamed pat g)).trans (List.Perm.of_eq (named_filter _ _ _))

def runPatterns (p : PackV4) (v : matching_kernel.View) (tab : Tables) :
    List Pattern → Bag → Result Bag
  | [], acc => .ok acc
  | pat :: rest, acc => do
    let rows ← runPattern p v tab pat
    runPatterns p v tab rest (join acc rows)

def answers (p : PackV4) (v : matching_kernel.View) (tab : Tables) (ps : List Pattern)
    (initial : Bag) (cols : List String) (unique : Bool) := do
  let rows ← runPatterns p v tab ps initial
  .ok (select rows cols unique)

theorem answers_exact (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : matching_kernel.View) (ps : List Pattern) (initial : Bag) (cols : List String) (unique : Bool) :
    answers p v tab ps initial cols unique ⦃ rows =>
      rows.Perm (select (bgp (reference input closed v) ps initial) cols unique) ⦄ := by
  have fold (xs ys : Bag) (eq : xs.Perm ys) :
      runPatterns p v tab ps xs ⦃ rows => rows.Perm (bgp (reference input closed v) ps ys) ⦄ := by
    induction ps generalizing xs ys with
    | nil =>
      rw [runPatterns, Aeneas.Std.WP.spec_ok]
      exact eq
    | cons pat rest ih =>
      rw [runPatterns]
      apply Aeneas.Std.WP.spec_bind (pattern_exact accepted cover stored v pat)
      intro rows order
      exact ih _ _ (join_perm eq order)
  unfold answers
  apply Aeneas.Std.WP.spec_bind (fold initial initial (.refl _))
  intro rows order
  rw [Aeneas.Std.WP.spec_ok]
  have projected : (project rows cols).Perm (project (bgp (reference input closed v) ps initial) cols) :=
    order.map _
  cases unique
  · exact projected
  · exact distinct_perm projected

end DatasetRoute.Indexed
