import crates.reasoner.src.v4.IndexedProof
import crates.reasoner.src.v4.Probes

/-! Q2. Interpret equality and set membership extensionally. Feed the actual
Pack coordinates to Rust base and the encoded request rows to Rust matches.
RDF comparison also covers a value that only occurs in this request. -/
open Aeneas Aeneas.Std ontokiln_pack.v4 ontokiln_reasoner.v4
open scoped Aeneas
open PackMatching PackMatching.Source RDF.Algebra RDF.Image
open DatasetUnion (spo)
namespace DatasetRoute.Extra
open Indexed

abbrev Code := overlay.Encoded RDF.Term
abbrev CodedRow := Array Code 3#usize

def code (tab : Tables) (t : RDF.Term) : Code :=
  (encode tab (.fixed t)).getD (.External t)

def value (tab : Tables) : Code → Option RDF.Term
  | .Stored id => tab.terms[id.val]?
  | .External t => some t

theorem recover (tab : Tables) (t : RDF.Term) : value tab (code tab t) = some t := by
  simp only [code, encode]
  split
  · rename_i h
    simp [value, U32.ofNatCore_val_eq, List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h.1),
      List.getElem_idxOf]
  · rfl

def equal : overlay.Equal RDF.Term := ⟨fun a b => .ok (decide (a = b))⟩

theorem agrees (tab : Tables) (slot : Slot) (t : RDF.Term) :
    overlay.agrees equal (encode tab slot) (code tab t) = .ok (accepts slot t) := by
  cases slot with
  | var => rfl
  | fixed x =>
    have hx : encode tab (.fixed x) = some (code tab x) := by
      simp only [code, encode]
      split <;> rfl
    rw [hx]
    by_cases same : x = t
    · subst x
      cases code tab t <;> simp [accepts, overlay.agrees, equal]
    · have ne : code tab x ≠ code tab t := by
        intro eq
        apply same
        exact Option.some.inj ((recover tab x).symm.trans ((congrArg (value tab) eq).trans (recover tab t)))
      cases a : code tab x <;> cases b : code tab t <;> simp_all [overlay.agrees, equal, accepts]

def triple (tab : Tables) (t : RDF.Triple) : CodedRow :=
  .make 3#usize [code tab (.resource t.subject), code tab (.resource (.iri t.predicate)), code tab t.object]

def pattern (tab : Tables) (pat : Pattern) : Array (Option Code) 3#usize :=
  .make 3#usize [encode tab pat.s, encode tab pat.p, encode tab pat.o]

theorem matches_exact (tab : Tables) (pat : Pattern) (t : RDF.Triple) :
    overlay.matches equal (pattern tab pat) (triple tab t) = .ok (acceptsTriple pat t) := by
  simp [overlay.matches, pattern, triple, overlay.at, Slice.index_usize, lift, agrees, acceptsTriple]
  split_ifs <;> simp_all

def added (tab : Tables) (pat : Pattern) : List RDF.Triple → Result (List RDF.Triple)
  | [] => .ok []
  | t :: ts => do
    let keep ← overlay.matches equal (pattern tab pat) (triple tab t)
    let tail ← added tab pat ts
    .ok (if keep then t :: tail else tail)

theorem added_exact (tab : Tables) (pat : Pattern) (ts : List RDF.Triple) :
    added tab pat ts = .ok (ts.filter (acceptsTriple pat)) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [added, matches_exact, ih, List.filter_cons]
    simp

/- Model HashSet membership, without any assumption on iteration order. -/
open Classical in
noncomputable def rows : overlay.Rows (List CodedRow) RDF.Term where
  empty := .ok []
  add xs x := .ok (x :: xs)
  contains_row xs x := .ok (decide (x ∈ xs))

private theorem injective (tab : Tables) : Function.Injective (triple tab) := by
  have inj : Function.Injective (code tab) := by
    intro x y eq
    simpa [recover] using congrArg (value tab) eq
  rintro ⟨s,p,o⟩ ⟨a,b,c⟩ h
  have eq := congrArg (fun r : CodedRow => r.val) h
  simp [triple, inj.eq_iff] at eq
  exact by simp [eq.1, eq.2.1, eq.2.2]

def packed (t : DatasetUnion.Triple) : Array U32 3#usize :=
  .make 3#usize [unword t.s,unword t.p,unword t.o]

def storedTriple (t : DatasetUnion.Triple) : CodedRow :=
  .make 3#usize [.Stored (unword t.s), .Stored (unword t.p), .Stored (unword t.o)]

variable {p : PackV4} {v : matching_kernel.View} {tab : Tables}
  {input : List RDF.Occurrence} {closed : List RDF.Quad}

private theorem stored_code {t : RDF.Term} {w : Word} (fit : tab.terms.length < defaultId)
    (mem : t ∈ tab.terms) (idx : w.val = tab.terms.idxOf t) :
    code tab t = .Stored (unword w) := by
  have lt := Nat.lt_trans (List.idxOf_lt_length_iff.mpr mem) fit
  simp [code, encode, mem, lt]
  apply UScalar.eq_of_val_eq
  simp [U32.ofNatCore_val_eq, idx]

theorem actual_coordinates (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    {t : DatasetUnion.Triple} (mem : t ∈ (visibleRows p v).map spo) :
    triple tab (RdfRows.decode (Delivery.dictionary tab) t) = storedTriple t := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
  let q := RdfRows.quad (Delivery.dictionary tab) r
  obtain ⟨h,used⟩ := Delivery.coordinates_for cover stored (List.mem_filter.mp hr).1
  change Delivery.columns r = Delivery.fields tab ⟨q,r.asserted,[]⟩ at h
  change ∀ t ∈ terms q, t ∈ tab.terms at used
  simp only [Delivery.columns, Delivery.fields, store, RDF.flatten, Prod.mk.injEq] at h
  obtain ⟨_,hs,hp,ho,_⟩ := h
  have s := stored_code cover.1 (used (.resource q.triple.subject) (by simp [terms,RDF.flatten])) hs
  have pred := stored_code cover.1 (used (.resource (.iri q.triple.predicate)) (by simp [terms,RDF.flatten])) hp
  have o := stored_code cover.1 (used q.triple.object (by simp [terms,RDF.flatten])) ho
  change triple tab q.triple = _
  simp only [triple, s, pred, o, storedTriple, spo]

open Classical in
theorem base_exact (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (extra : List RDF.Triple) {t : DatasetUnion.Triple} (mem : t ∈ (visibleRows p v).map spo) :
    overlay.base rows (extra.map (triple tab)) (packed t) = .ok
      (if RdfRows.decode (Delivery.dictionary tab) t ∈ extra then none else some (storedTriple t)) := by
  have eq := actual_coordinates cover stored mem
  have iff : storedTriple t ∈ extra.map (triple tab) ↔ RdfRows.decode (Delivery.dictionary tab) t ∈ extra := by
    rw [← eq, List.mem_map_of_injective (injective tab)]
  unfold storedTriple at *
  simp [overlay.base, rows, packed, lift, overlay.at, Slice.index_usize]
  split <;> simp_all

def readRow (tab : Tables) (row : CodedRow) : Option RDF.Triple := do
  let [s,p,o] := row.val | none
  return (← RDF.check ⟨none, ← value tab s, ← value tab p, ← value tab o⟩).triple

theorem read_triple (tab : Tables) (t : RDF.Triple) :
    readRow tab (triple tab t) = some t := by
  simp [readRow, triple, recover, RDF.check]

/-- Replay the lazy filter_map. The observed coordinates must be exactly
the stored row, including its object, whenever the base callback emits. -/
noncomputable def retain (tab : Tables) (extra : List RDF.Triple) :
    List DatasetUnion.Triple → Result (List RDF.Triple)
  | [] => .ok []
  | t :: ts => do
    let out ← overlay.base rows (extra.map (triple tab)) (packed t)
    let tail ← retain tab extra ts
    match out with
    | none => .ok tail
    | some row =>
      match readRow tab row with
      | some fact => .ok (fact :: tail)
      | none => .fail .panic

theorem retained (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (extra : List RDF.Triple) (ts : List DatasetUnion.Triple)
    (mem : ∀ t ∈ ts, t ∈ (visibleRows p v).map spo) :
    retain tab extra ts = .ok ((ts.map (RdfRows.decode (Delivery.dictionary tab))).filter
      (fun t => decide (t ∉ extra))) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [retain, base_exact cover stored extra (mem t (by simp)), ih (fun x h => mem x (by simp [h]))]
    rw [← actual_coordinates cover stored (mem t (by simp))]
    by_cases h : RdfRows.decode (Delivery.dictionary tab) t ∈ extra <;> simp [h, read_triple]

noncomputable def combined (tab : Tables) (extra : List RDF.Triple) (pat : Pattern)
    (ts : List DatasetUnion.Triple) := do
  let base ← retain tab extra ts
  let overlayRows ← added tab pat (RDF.distinct extra)
  .ok (base ++ overlayRows)

def snapshotData (input : List RDF.Occurrence) (closed : List RDF.Quad) (v : matching_kernel.View)
    (extra : List RDF.Triple) : Data :=
  data (input.map Prod.snd) closed (RdfRows.view (decodeView v)) extra

theorem combined_exact (accepted : matching.PackV4.index_integrity p = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack p).model.physical)
    (v : matching_kernel.View) (extra : List RDF.Triple) (pat : Pattern) :
    (do let ts ← readDefault p v (keys tab pat)
        combined tab extra pat ts) ⦃ result =>
      result.Perm ((snapshotData input closed v extra).graph.filter (acceptsTriple pat)) ⦄ := by
  apply Aeneas.Std.WP.spec_bind (Aeneas.Std.WP.spec_and
    (default_keys accepted v (keys tab pat)) (default_decoded accepted cover stored v pat))
  rintro ts ⟨⟨_,m⟩,eq⟩
  unfold combined
  rw [retained cover stored extra ts (fun t h => ((m t).mp h).1), added_exact]
  simp
  have h := (eq.filter (fun t => decide (t ∉ extra))).append
    (List.Perm.refl ((RDF.distinct extra).filter (acceptsTriple pat)))
  let d := reference input closed v
  have nd : d.graph.Nodup := RDF.distinct_nodup _
  apply h.trans
  apply (overlay_exact nd extra pat).trans
  apply List.Perm.filter
  apply (List.perm_ext_iff_of_nodup (RDF.distinct_nodup _) (RDF.distinct_nodup _)).mpr
  intro t
  simp [d, reference, data]

end DatasetRoute.Extra
