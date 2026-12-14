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

open RDF.Algebra

private theorem distinct_perm {α : Type} [DecidableEq α] {xs ys : List α} (h : xs.Perm ys) :
    (RDF.distinct xs).Perm (RDF.distinct ys) :=
  (List.perm_ext_iff_of_nodup (RDF.distinct_nodup _) (RDF.distinct_nodup _)).mpr
    (fun x => by simp only [RDF.mem_distinct, h.mem_iff])

private theorem join_perm {xs ys left right : Bag} (h : xs.Perm ys) (k : left.Perm right) :
    (join xs left).Perm (join ys right) := by
  unfold join
  apply List.Perm.trans (h.flatMap_right _)
  clear h
  induction ys with
  | nil => exact .refl _
  | cons y ys ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    exact ((k.filter (compatible y)).map (merge y)).append ih

theorem query_perm {g g' : List RDF.Triple} (h : g.Perm g')
    (ps : List Pattern) (initial : Bag) (cols : List String) (unique : Bool) :
    (select (bgp ⟨g, []⟩ ps initial) cols unique).Perm
      (select (bgp ⟨g', []⟩ ps initial) cols unique) := by
  have step (p : Pattern) : (scan ⟨g, []⟩ p).Perm (scan ⟨g', []⟩ p) := by
    cases e : p.graph with
    | none => simpa only [scan, e] using h.filterMap (matchTriple p [])
    | some => simp [scan, e]
  have bag (xs ys : Bag) (eq : xs.Perm ys) :
      (bgp ⟨g, []⟩ ps xs).Perm (bgp ⟨g', []⟩ ps ys) := by
    induction ps generalizing xs ys with
    | nil => exact eq
    | cons p ps ih => exact ih _ _ (join_perm eq (step p))
  have proj : (project (bgp ⟨g, []⟩ ps initial) cols).Perm
      (project (bgp ⟨g', []⟩ ps initial) cols) := (bag initial initial (.refl _)).map _
  cases unique
  · exact proj
  · exact distinct_perm proj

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
