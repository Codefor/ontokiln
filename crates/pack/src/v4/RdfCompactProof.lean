import crates.compiler.src.v4_materialize.RdfCodecProof
import crates.compiler.src.v4_materialize.RdfSaturationProof
import crates.pack.src.v4.CompileRowsProof
import crates.pack.src.v4.RdfColumns

/-! From the successful result of extracted saturation to physical columns.
The source adapter may group occurrences or split them. Its contract is
on the *input* of the sort, and covers the complete document relation.
The parallel sort has to be a permutation ordered by all four words. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas
namespace CompileRows.Source
open RDF.Image RDF.Datalog
open RdfRefinement (Vocabulary encode)

abbrev Entry := Row Quad U32
def key (v : Vocabulary) (q : RDF.Quad) : Quad := (encode v.code q).val
def leKey (a b : Quad) : Prop := a.map UScalar.val ≤ b.map UScalar.val
def derived (q : RdfRefinement.Row) : Entry := ⟨q.val, false, []⟩

structure Prepared (v : Vocabulary) (docs : List String) (input : List RDF.Occurrence)
    (seed : List RDF.Quad) (inferred : List RdfRefinement.Row)
    (explicitRows xs : List Entry) : Prop where
  seeds : ∀ q, q ∈ seed ↔ q ∈ input.map Prod.snd
  keys : (explicitRows.map Row.quad).Perm (seed.map (key v))
  flags : ∀ r ∈ explicitRows, r.asserted = true
  origins : ∀ k d, (∃ r ∈ explicitRows, r.quad = k ∧ d ∈ r.docs.map UScalar.val) ↔
    ∃ e ∈ input, key v e.2 = k ∧ docs.idxOf e.1 = d
  perm : xs.Perm (explicitRows ++ inferred.map derived)
  order : (xs.map Row.quad).Pairwise leKey

private theorem anti (a b : Quad) (ab : leKey a b) (ba : leKey b a) : a = b :=
  List.map_injective_iff.mpr (fun _ _ => UScalar.eq_of_val_eq) (le_antisymm (show a.map UScalar.val ≤ b.map UScalar.val from ab) ba)

private theorem doc_unique (xs : List U32) : (xs.eraseDups.map UScalar.val).Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons, List.map_cons, List.nodup_cons]
    refine ⟨?_, doc_unique _⟩
    rintro mem
    obtain ⟨y, hy, eq⟩ := List.mem_map.mp mem
    have same : y = x := UScalar.eq_of_val_eq eq
    simp [same] at hy
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem reorder {α β : Type} (f : α → β) (ys : List β) (xs : List α)
    (p : ys.Perm (xs.map f)) : ∃ zs : List α, zs.Perm xs ∧ ys = zs.map f := by
  induction ys generalizing xs with
  | nil =>
    have := p.length_eq
    simp at this
    subst xs
    exact ⟨[], .refl _, rfl⟩
  | cons y ys ih =>
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (p.mem_iff.mp (List.mem_cons_self ..))
    obtain ⟨l, r, rfl⟩ := List.append_of_mem hx
    have move : (l ++ x :: r).Perm (x :: (l ++ r)) := List.perm_middle
    obtain ⟨zs, perm, rfl⟩ := ih (l ++ r) (p.trans (move.map f)).cons_inv
    exact ⟨x :: zs, (perm.cons x).trans move.symm, rfl⟩

variable {v : Vocabulary} {docs : List String} {input : List RDF.Occurrence}
  {seed closed : List RDF.Quad} {rs : List Rule} {inferred : List RdfRefinement.Row}
  {explicitRows xs : List Entry}

private theorem asserted_at (h : Prepared v docs input seed inferred explicitRows xs)
    (nd : ((merge none xs).map Row.quad).Nodup)
    (r : Entry) (hr : r ∈ merge none xs) :
    r.asserted = true ↔ r.quad ∈ seed.map (key v) := by
  rw [← h.keys.mem_iff, List.mem_map]
  have onKey := assertions xs r.quad
  constructor
  · intro yes
    obtain ⟨a, ha, same, flag⟩ := onKey.mp ⟨r, hr, rfl, yes⟩
    rcases List.mem_append.mp (h.perm.mem_iff.mp ha) with mem | mem
    · exact ⟨a, mem, same⟩
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      contradiction
  · rintro ⟨a, ha, same⟩
    obtain ⟨b, hb, eq, flag⟩ := onKey.mpr
      ⟨a, h.perm.mem_iff.mpr (List.mem_append_left _ ha), same, h.flags _ ha⟩
    rwa [List.inj_on_of_nodup_map nd hb hr eq] at flag

private theorem origins_at (h : Prepared v docs input seed inferred explicitRows xs)
    (nd : ((merge none xs).map Row.quad).Nodup)
    (r : Entry) (hr : r ∈ merge none xs) (d : Nat) :
    d ∈ (canonical r.docs).map UScalar.val ↔
      ∃ e ∈ input, key v e.2 = r.quad ∧ docs.idxOf e.1 = d := by
  rw [← h.origins, List.mem_map]
  constructor
  · rintro ⟨id, mem, rfl⟩
    obtain ⟨a, ha, same, src⟩ := (documents xs r.quad id).mp
      ⟨r, hr, rfl, (member _ _).mp mem⟩
    rcases List.mem_append.mp (h.perm.mem_iff.mp ha) with mem | mem
    · exact ⟨a, mem, same, List.mem_map.mpr ⟨_, src, rfl⟩⟩
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp mem
      simp [derived] at src
  · rintro ⟨a, ha, same, src⟩
    obtain ⟨id, mem, rfl⟩ := List.mem_map.mp src
    obtain ⟨b, hb, eq, has⟩ := (documents xs r.quad id).mpr
      ⟨a, h.perm.mem_iff.mpr (List.mem_append_left _ ha), same, mem⟩
    rw [List.inj_on_of_nodup_map nd hb hr eq] at has
    exact ⟨id, (member _ _).mpr has, rfl⟩

private theorem physical_keys
    (h : Prepared v docs input seed inferred explicitRows xs)
    (result : ∀ a, a ∈ inferred ↔ a ∈ closed.map (encode v.code) ∧
      a ∉ seed.map (encode v.code))
    (k : Quad) :
    k ∈ (merge none xs).map Row.quad ↔
      k ∈ (RDF.quads (input.map Prod.snd) closed .closure).map (key v) := by
  rw [List.mem_map, exact_union (fun r : Entry => r.quad = k)
    (by intro a b eq; simp [combine, eq])]
  simp only [Option.toList_none, List.nil_append, ← List.mem_map]
  rw [(h.perm.map Row.quad).mem_iff, List.map_append, List.mem_append, h.keys.mem_iff]
  simp only [List.map_map, List.mem_map, RDF.quads, RDF.mem_distinct, List.mem_append, h.seeds]
  constructor
  · rintro (⟨q, hq, eq⟩ | ⟨r, hr, eq⟩)
    · exact ⟨q, Or.inl hq, eq⟩
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ((result _).mp hr).1
    exact ⟨q, Or.inr hq, eq⟩
  · rintro ⟨q, hq | hq, rfl⟩
    · exact Or.inl ⟨q, hq, rfl⟩
    by_cases mem : encode v.code q ∈ seed.map (encode v.code)
    · obtain ⟨a, ha, eq⟩ := List.mem_map.mp mem
      exact Or.inl ⟨a, List.mem_map.mp ((h.seeds _).mp ha), congrArg Aeneas.Std.Array.val eq⟩
    · exact Or.inr ⟨encode v.code q, (result _).mpr ⟨List.mem_map.mpr ⟨_, hq, rfl⟩, mem⟩, rfl⟩

private theorem assemble (h : Prepared v docs input seed inferred explicitRows xs)
    (ok : build seed rs = some closed)
    (cover : ∀ t, some t ∈ domain seed rs → t ∈ v.terms)
    (listed : ∀ e ∈ input, e.1 ∈ docs)
    (result : ∀ a, a ∈ inferred ↔ a ∈ closed.map (encode v.code) ∧
      a ∉ seed.map (encode v.code)) :
    Aligned UScalar.val ⟨v.terms, docs⟩ input closed
      ((merge none xs).foldl (emit canonical) empty) := by
  let all := RDF.quads (input.map Prod.snd) closed .closure
  let rows := merge none xs
  have seedIn (q : RDF.Quad) (hq : q ∈ seed) : q ∈ all := by
    simp [all, RDF.quads, (h.seeds q).mp hq]
  have inside (q : RDF.Quad) (hq : q ∈ all) : Inside (domain seed rs) q := by
    apply consequence_inside
    simp only [all, RDF.quads, RDF.mem_distinct, List.mem_append] at hq
    exact hq.elim (fun x => (consequence_model seed rs).1 q ((h.seeds q).mpr x))
      ((build_exact _ _ _ ok).2 q).mp
  have covered : Covers ⟨v.terms, docs⟩ (snapshot input closed) := by
    refine ⟨v.fits, ?_⟩
    intro f hf
    obtain ⟨mem, _, origins⟩ := (snapshot_exact _ _ _).mp hf
    obtain ⟨g, s, p, o⟩ := inside f.quad (by simpa [all, RDF.quads] using mem)
    constructor
    · intro t ht
      apply cover
      simp only [terms, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with hg | rfl | rfl | rfl
      · rw [Option.mem_toList] at hg
        rwa [← hg]
      · exact s
      · exact p
      · exact o
    · intro doc hd
      rw [origins] at hd
      exact listed (doc, f.quad) (((RDF.sources_exact input f.quad).2 doc).mp hd)
  have inj (a) (ha : a ∈ all) (b) (hb : b ∈ all) (eq : key v a = key v b) : a = b :=
    RdfRefinement.encode_inj (v.codec _ cover) (inside _ ha) (inside _ hb)
      (Aeneas.Std.Array.ext _ _ eq)
  have nd : (rows.map Row.quad).Nodup := unique_keys leKey anti xs h.order
  have p : (rows.map Row.quad).Perm (all.map (key v)) :=
    (List.perm_ext_iff_of_nodup nd (((RDF.quads_exact _ _ _).1).map_on inj)).mpr
      (physical_keys h result)
  obtain ⟨qs, perm, eq⟩ := reorder (key v) _ _ p
  let fact := fun q => RDF.Image.Fact.mk q (decide (q ∈ input.map Prod.snd)) (RDF.sources input q)
  have pair (i : Nat) (q : RDF.Quad) (atQ : qs[i]? = some q) :
      q ∈ all ∧ ∃ r, rows[i]? = some r ∧ r.quad = key v q := by
    refine ⟨perm.mem_iff.mp (List.mem_of_getElem? atQ), ?_⟩
    have e := congrArg (fun l => l[i]?) eq
    simp only [List.getElem?_map, atQ, Option.map_some] at e
    exact Option.map_eq_some_iff.mp e
  obtain ⟨keys, flags, _⟩ := layout canonical (empty (Q := Quad)) rows
  refine ⟨covered, qs.map fact, perm.map fact, ?_, ?_, ?_, ?_⟩
  · rw [keys, show (empty (Q := Quad) (D := U32)).quads = [] from rfl, List.nil_append]
    exact nd
  · rw [keys, show (empty (Q := Quad) (D := U32)).quads = [] from rfl, List.nil_append, eq,
      List.map_map, List.map_map]
    exact List.map_congr_left (fun q _ => v.image_coordinates docs (fact q))
  · rw [flags, show (empty (Q := Quad) (D := U32)).flags = [] from rfl, List.nil_append]
    apply List.ext_getElem
    · simpa using congrArg List.length eq
    intro i hi hj
    have hq : i < qs.length := by simpa using hj
    obtain ⟨mem, r, atR, same⟩ := pair i _ (List.getElem?_eq_getElem hq)
    have bit := asserted_at h nd r (List.mem_of_getElem? atR)
    rw [same] at bit
    have actual : r.asserted = decide (qs[i] ∈ input.map Prod.snd) := by
      rw [Bool.eq_iff_iff, bit, decide_eq_true_iff, ← h.seeds]
      exact ⟨by
        intro found
        obtain ⟨x, hx, e⟩ := List.mem_map.mp found
        exact inj x (seedIn x hx) _ mem e ▸ hx, fun hx => List.mem_map.mpr ⟨_, hx, rfl⟩⟩
    obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp atR
    simpa [fact] using actual
  · intro i f atF
    rw [List.getElem?_map] at atF
    obtain ⟨q, atQ, rfl⟩ := Option.map_eq_some_iff.mp atF
    obtain ⟨mem, r, atR, same⟩ := pair i q atQ
    refine ⟨canonical r.docs, source_slice canonical rows i r atR, ?_⟩
    have names := RDF.sources_exact input q
    have unique := names.1.map_on (f := docs.idxOf)
      (fun x hx _ _ => (List.idxOf_inj (listed (x,q) ((names.2 x).mp hx))).mp)
    apply (List.perm_ext_iff_of_nodup (doc_unique (sorted r.docs)) unique).mpr
    intro d
    change d ∈ (canonical r.docs).map UScalar.val ↔ _
    rw [origins_at h nd _ (List.mem_of_getElem? atR), same, List.mem_map]
    constructor
    · rintro ⟨⟨doc, a⟩, src, e, id⟩
      have ha := (h.seeds a).mpr (List.mem_map.mpr ⟨(doc,a), src, rfl⟩)
      have sameQ := inj a (seedIn a ha) q mem e
      subst a
      exact ⟨doc, (names.2 doc).mpr src, id⟩
    · rintro ⟨doc, src, id⟩
      exact ⟨(doc,q), (names.2 doc).mp src, rfl, id⟩

/-- The sorted adapter premise of Lifecycle.rdf_build follows from the
same Prepared input used by compact_image. -/
theorem prepared_order (statements : List Statement)
    (h : Prepared v docs input seed inferred explicitRows (statements.map row)) :
    (statements.map Statement.quad).Perm (seed.map (encode v.code) ++ inferred) := by
  apply (List.map_perm_map_iff (fun a b => Aeneas.Std.Array.ext a b :
    Function.Injective (fun q : RdfRefinement.Row => q.val))).mp
  have p := h.perm.map Row.quad
  rw [List.map_append] at p
  have next := p.trans (h.keys.append_right _)
  rw [List.map_append]
  simp only [List.map_map, Function.comp_def] at next ⊢
  exact next

/-- Directly consumes the successful Exact postcondition of rdf_build.
No closure, multiplicity, flag or source fact is required of the output. -/
theorem compact_image {A : Type} {adapter : compile_rows.Input A} {items : A → List Statement}
    (ops : Operations adapter items) (i : A) (c : compile_rows.Columns)
    (success : RdfRefinement.Exact seed rs v.code (seed.map (encode v.code)) .Done inferred)
    (cover : ∀ t, some t ∈ domain seed rs → t ∈ v.terms)
    (listed : ∀ e ∈ input, e.1 ∈ docs)
    (h : Prepared v docs input seed inferred explicitRows ((items i).map row))
    (q : c.quads.val = []) (f : c.flags.val = []) (o : c.offsets.val = []) (d : c.ids.val = [])
    (count : (items i).length + 1 ≤ Usize.max)
    (space : ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max) :
    compile_rows.compact adapter i c ⦃ out => ∃ facts, build seed rs = some facts ∧
      Aligned UScalar.val ⟨v.terms, docs⟩ input facts (view out) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (compact_correct ops i c q f o d count space)
  intro out compacted
  unfold RdfRefinement.Exact at success
  cases ok : build seed rs with
  | none => simp [ok] at success
  | some facts =>
    rw [ok] at success
    rw [compacted]
    exact ⟨facts, rfl, assemble h ok cover listed success.2.2.1⟩

/-- One explicit entry per occurrence is always possible before sorting.
The production source adapter may coalesce the same input relation. -/
theorem prepared_inputs (v : Vocabulary) (docs : List String) (input : List RDF.Occurrence)
    (inferred : List RdfRefinement.Row) (fits : docs.length < 4294967296) :
    ∃ explicitRows xs, Prepared v docs input (input.map Prod.snd) inferred explicitRows xs := by
  let num := fun doc : String => U32.ofNatCore (docs.idxOf doc)
    (Nat.lt_of_le_of_lt List.idxOf_le_length fits)
  let source := fun e : RDF.Occurrence => Row.mk (key v e.2) true [num e.1]
  let es := input.map source
  let ys := es ++ inferred.map derived
  let cmp := fun a b : Entry => decide (a.quad.map UScalar.val ≤ b.quad.map UScalar.val)
  refine ⟨es, ys.mergeSort cmp, fun _ => Iff.rfl, ?_, ?_, ?_, List.mergeSort_perm _ _, ?_⟩
  · simp [es, source, List.map_map, Function.comp_def]
  · intro r hr
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hr
    rfl
  · intro k d
    simp [es, source, num, U32.ofNatCore_val_eq, eq_comm]
  · rw [List.pairwise_map]
    have sorted : (ys.mergeSort cmp).Pairwise (fun a b => cmp a b = true) :=
      List.pairwise_mergeSort
        (by intro a b c; simp only [cmp, decide_eq_true_iff]; exact le_trans)
        (by intro a b; simp only [cmp, Bool.or_eq_true, decide_eq_true_iff]; exact le_total _ _) ys
    exact sorted.imp (fun h => of_decide_eq_true h)

end CompileRows.Source
