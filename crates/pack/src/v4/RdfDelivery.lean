import crates.pack.src.v4.RdfRows
import crates.pack.src.v4.RdfImage
import crates.reasoner.src.v4.Algebra
import src.shacl.RdfValidation

/-! Compare the physical GSPO and assertion columns with a logical image.
The index order must not affect bindings, multiplicities or path counts. -/
namespace PackMatching.Delivery
open RdfRows RDF.Image
open DatasetUnion (spo)

def dictionary (tab : Tables) : Dictionary where
  resource := fun i => match tab.terms[i.val]? with
    | some (.resource r) => r
    | _ => .iri ""
  predicate := fun i => match tab.terms[i.val]? with
    | some (.resource (.iri p)) => p
    | _ => ""
  object := fun i => tab.terms[i.val]?.getD (.resource (.iri ""))

def columns (r : Row) :=
  (r.quad.graph.val, r.quad.subject.val, r.quad.predicate.val, r.quad.object.val, r.asserted)

def fields (tab : Tables) (f : Fact) :=
  let row := store tab f
  (row.graph, row.s, row.p, row.o, row.asserted)

/-- Direct condition on physical storage before any view or lookup. -/
def Stored (tab : Tables) (input : List RDF.Occurrence) (closed : List RDF.Quad)
    (rows : List Row) :=
  (rows.map columns).Perm ((snapshot input closed).map (fields tab))

variable {tab : Tables} {input : List RDF.Occurrence} {closed : List RDF.Quad} {rows : List Row}

private theorem back (t : RDF.Term) (h : t ∈ tab.terms) :
    tab.terms[tab.terms.idxOf t]? = some t := by
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h), List.getElem_idxOf]

private theorem decoded (cover : Covers tab (snapshot input closed))
    {r : Row} {f : Fact} (hf : f ∈ snapshot input closed) (eq : columns r = fields tab f) :
    quad (dictionary tab) r = f.quad ∧ r.asserted = f.asserted := by
  obtain ⟨⟨g, s, p, o⟩, a, docs⟩ := f
  have used := (cover.2 _ hf).1
  simp only [columns, fields, store, RDF.flatten, Prod.mk.injEq] at eq
  obtain ⟨hg, hs, hp, ho, bit⟩ := eq
  have sub := back (.resource s) (used _ (by simp [terms, RDF.flatten]))
  have pred := back (.resource (.iri p)) (used _ (by simp [terms, RDF.flatten]))
  have obj := back o (used _ (by simp [terms, RDF.flatten]))
  refine ⟨?_, bit⟩
  cases g with
  | none =>
    have same : r.quad.graph = maxWord := Fin.ext hg
    simp [quad, decode, dictionary, spo, same, hs, hp, ho, sub, pred, obj]
  | some graph =>
    have present := used (.resource graph) (by simp [terms, RDF.flatten])
    have lt := Nat.lt_trans (List.idxOf_lt_length_iff.mpr present) cover.1
    have ne : r.quad.graph ≠ maxWord := by
      intro h
      have v : r.quad.graph.val = defaultId := congrArg Fin.val h
      exact Nat.ne_of_lt lt (hg.symm.trans v)
    change r.quad.graph.val = tab.terms.idxOf (.resource graph) at hg
    simp [quad, decode, dictionary, spo, ne, hg, hs, hp, ho, sub, pred, obj, back _ present]

private theorem row_fact (stored : Stored tab input closed rows) {r : Row} (hr : r ∈ rows) :
    ∃ f ∈ snapshot input closed, columns r = fields tab f := by
  obtain ⟨f, hf, eq⟩ := List.mem_map.mp (stored.mem_iff.mp (List.mem_map_of_mem hr))
  exact ⟨f, hf, eq.symm⟩

/-- Every physical coordinate refers to the first occurrence of the
decoded term. This holds even if unused dictionary entries are repeated. -/
theorem coordinates_for (cover : Covers tab (snapshot input closed))
    (stored : Stored tab input closed rows) {r : Row} (hr : r ∈ rows) :
    let q := quad (dictionary tab) r
    columns r = fields tab ⟨q, r.asserted, []⟩ ∧ ∀ t ∈ terms q, t ∈ tab.terms := by
  obtain ⟨f,hf,eq⟩ := row_fact stored hr
  obtain ⟨h,b⟩ := decoded cover hf eq
  dsimp only
  rw [h,b]
  exact ⟨eq,(cover.2 f hf).1⟩

theorem faithful (cover : Covers tab (snapshot input closed))
    (stored : Stored tab input closed rows) : Faithful (dictionary tab) rows := by
  constructor
  · intro x hx y hy he
    obtain ⟨a, ha, hax⟩ := row_fact stored hx
    obtain ⟨b, hb, hby⟩ := row_fact stored hy
    have eq : a.quad.triple = b.quad.triple :=
      (congrArg RDF.Quad.triple (decoded cover ha hax).1).symm.trans
        (he.trans (congrArg RDF.Quad.triple (decoded cover hb hby).1))
    simp only [columns, fields, store, RDF.flatten, Prod.mk.injEq, eq] at hax hby
    unfold spo
    rw [show x.quad.subject = y.quad.subject from Fin.ext (hax.2.1.trans hby.2.1.symm),
      show x.quad.predicate = y.quad.predicate from Fin.ext (hax.2.2.1.trans hby.2.2.1.symm),
      show x.quad.object = y.quad.object from Fin.ext (hax.2.2.2.1.trans hby.2.2.2.1.symm)]
  · intro x hx y hy he
    obtain ⟨a, ha, hax⟩ := row_fact stored hx
    obtain ⟨b, hb, hby⟩ := row_fact stored hy
    obtain ⟨ax, bx⟩ := decoded cover ha hax
    obtain ⟨ay, by'⟩ := decoded cover hb hby
    have eq := ax.symm.trans (he.trans ay)
    rw [bx, by', ((snapshot_exact _ _ _).mp ha).2.1, ((snapshot_exact _ _ _).mp hb).2.1, eq]

private theorem bits (cover : Covers tab (snapshot input closed))
    (stored : Stored tab input closed rows) (bit : Bool) (q : RDF.Quad) :
    relation (dictionary tab) rows bit q ↔
    (q ∈ input.map Prod.snd ∨ q ∈ closed) ∧ bit = decide (q ∈ input.map Prod.snd) := by
  constructor
  · rintro ⟨r, hr, rfl, rfl⟩
    obtain ⟨f, hf, eq⟩ := row_fact stored hr
    obtain ⟨hq, hb⟩ := decoded cover hf eq
    rw [hb, hq]
    exact ⟨((snapshot_exact _ _ _).mp hf).1, ((snapshot_exact _ _ _).mp hf).2.1⟩
  · rintro ⟨present, flag⟩
    let f : Fact := ⟨q, bit, RDF.sources input q⟩
    have hf : f ∈ snapshot input closed := (snapshot_exact _ _ _).mpr ⟨present, flag, rfl⟩
    obtain ⟨r, hr, eq⟩ := List.mem_map.mp (stored.mem_iff.mpr (List.mem_map_of_mem hf))
    exact ⟨r, hr, (decoded cover hf eq).2, (decoded cover hf eq).1⟩

theorem graph (cover : Covers tab (snapshot input closed))
    (stored : Stored tab input closed rows) (v : View) (t : RDF.Triple) :
    RDF.defaultGraph (interpret (dictionary tab) rows) (view v) t ↔
      t ∈ RDF.unionGraph (input.map Prod.snd) closed (view v) := by
  rw [(RDF.union_exact _ _ _).2]
  apply exists_congr
  intro g
  cases v <;> simp [RDF.visible, view, interpret, RDF.dataset, bits cover stored] <;> grind

/-- Lift equality of encoded rows to decoded rows without erasing duplicate
solutions. No assumption on the order chosen by either side. -/
private theorem lift_columns {α β γ δ : Type} {xs : List α} {ys : List β}
    (key : α → γ) (code : β → γ) (left : α → δ) (right : β → δ)
    (pairs : (xs.map key).Perm (ys.map code))
    (read : ∀ x ∈ xs, ∀ y ∈ ys, key x = code y → left x = right y) :
    (xs.map left).Perm (ys.map right) := by
  induction xs generalizing ys with
  | nil =>
    have nil := pairs.length_eq
    simp at nil
    simp [List.length_eq_zero_iff.mp nil.symm]
  | cons x xs ih =>
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp (pairs.mem_iff.mp (List.mem_cons_self (a := key x)))
    obtain ⟨a,b,rfl⟩ := List.append_of_mem hy
    rw [List.map_cons, List.map_append, List.map_cons, eq] at pairs
    rw [List.map_cons, read x List.mem_cons_self y hy eq.symm, List.map_append, List.map_cons]
    apply List.perm_cons_append_cons
    rw [← List.map_append]
    refine ih ?_ ?_
    · rw [List.map_append]
      exact (pairs.trans List.perm_middle).cons_inv
    · intro z hz t ht
      exact read z (by simp [hz]) t (by simp at ht ⊢; grind)

/-- The scan keeps individual graph IDs, including the physical default.
Assertion status is tested before discarding any graph component. -/
theorem visible_rows (cover : Covers tab (snapshot input closed))
    (stored : Stored tab input closed rows) (v : View) :
    ((rows.filter (matchesRow {view := v})).map (quad (dictionary tab))).Perm
      (RDF.quads (input.map Prod.snd) closed (view v)) := by
  have pairs := lift_columns columns (fields tab)
    (fun r => (quad (dictionary tab) r, r.asserted)) (fun f => (f.quad, f.asserted))
    stored (fun _ _ _ hf eq => Prod.ext (decoded cover hf eq).1 (decoded cover hf eq).2)
  have seen := (pairs.filter (fun x => visible v x.2)).map Prod.fst
  simp only [List.filter_map, List.map_map, snapshot, Function.comp_def] at seen
  let seed := input.map Prod.snd
  let selected := fun q : RDF.Quad => visible v (decide (q ∈ seed))
  have equal : ((RDF.quads seed closed .closure).filter selected).Perm
      (RDF.quads seed closed (view v)) := by
    apply (List.perm_ext_iff_of_nodup
      (List.Pairwise.filter _ (RDF.quads_exact _ _ _).1) (RDF.quads_exact _ _ _).1).mpr
    intro q
    cases v <;> simp [selected, view, visible, RDF.quads] <;> grind
  apply List.Perm.trans _ equal
  rw [show matchesRow {view := v} = fun x => visible v x.asserted from rfl]
  rw [show (fun q : RDF.Quad => q) = id from rfl, List.map_id] at seen
  exact seen

open RDF.Algebra

theorem query_perm {g g' : List RDF.Triple} (h : g.Perm g')
    (ps : List Pattern) (initial : Bag) (cols : List String) (unique : Bool) :
    (select (bgp ⟨g, []⟩ ps initial) cols unique).Perm
      (select (bgp ⟨g', []⟩ ps initial) cols unique) :=
  answers_perm h (.refl []) ps initial cols unique

open RDF.Paths

private theorem denotes_same {xs ys : List RDF.Term} (eq : ∀ x, x ∈ xs ↔ x ∈ ys)
    (edge : String → Rel) (p : Path) :
    denotes xs edge p = denotes ys edge p := by
  induction p with
  | pred => rfl
  | inverse _ ih | plus _ ih => simp only [denotes, ih]
  | seq _ _ ih jh | alt _ _ ih jh => simp only [denotes, ih, jh]
  | optional _ ih | star _ ih => simp only [denotes, ih, eq]

theorem path_perm {g g' : List RDF.Triple} (h : g.Perm g') (x : RDF.Term) (p : Path) :
    (values g x p).Perm (values g' x p) := by
  have pred : predicate g = predicate g' := by
    funext iri s o
    simp only [predicate, h.mem_iff]
  have ns : (nodes g).Perm (nodes g') := distinct_perm (h.flatMap_right _)
  have hv (l : List RDF.Triple) : nodes l ⊆ RDF.distinct (x :: nodes l) :=
    fun y hy => (RDF.mem_distinct _ _).mpr (List.mem_cons_of_mem _ hy)
  apply (List.perm_ext_iff_of_nodup (RDF.distinct_nodup _) (RDF.distinct_nodup _)).mpr
  intro y
  change y ∈ values g x p ↔ y ∈ values g' x p
  rw [(values_exact _ _ _ _).2, (values_exact g' _ _ _).2, edges_exact _ _ (hv g),
    edges_exact _ _ (hv g'), pred]
  rw [denotes_same (xs := RDF.distinct (x :: nodes g)) (ys := RDF.distinct (x :: nodes g'))
    (fun z => by simp only [RDF.mem_distinct, List.mem_cons, ns.mem_iff])]

end PackMatching.Delivery
