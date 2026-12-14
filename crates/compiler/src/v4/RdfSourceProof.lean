import crates.compiler.src.v4.SourceIdsProof
import crates.compiler.src.v4.RdfRemapProof
import crates.pack.src.v4.RdfCompactProof

/-! From parsed documents to Prepared, the precondition of compact_image.
Rust flatten emits two independent vectors. The empty-offset convention
in source_statements pairs them by position after term ID remapping. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4
open scoped Aeneas
open RdfRefinement (Vocabulary encode)
namespace SourceIds.Source

abbrev Documents := List (String × List RDF.Quad)
abbrev Raw := RdfRefinement.Row

def names (ds : Documents) := ds.map Prod.fst
def seed (ds : Documents) := (occurrences ds).map Prod.snd

/-- The adapter enumerates the documents in metadata order, including
empty batches, with each document's local IDs already remapped. -/
def Enumerated (v : Vocabulary) (ds : Documents) (bs : List (Batch Raw)) : Prop :=
  bs.map (fun b => (b.1.val, b.2.val)) =
    (numbered ds).map (fun p => (p.1.map (encode v.code), p.2))

/-- Sequence the remapper on document-local encodings, retaining the
order of the indexed parallel iterator used by compile_parsed. -/
def remapDocuments (localV : String → Vocabulary) (maps : String → Slice U32) :=
  RdfRefinement.Plan.each fun p : String × List RDF.Quad =>
    RdfRefinement.Remap.rows (maps p.1) (p.2.map (encode (localV p.1).code))

theorem remap_documents (ds : Documents) (v : Vocabulary)
    (localV : String → Vocabulary) (maps : String → Slice U32)
    (slots : ∀ p ∈ ds, RdfRefinement.Remap.Corresponds (localV p.1) v (maps p.1))
    (covered : ∀ p ∈ ds, ∀ q ∈ p.2, ∀ t ∈ RDF.Image.terms q, t ∈ (localV p.1).terms) :
    remapDocuments localV maps ds ⦃ rows =>
      (∀ q ∈ seed ds, ∀ t ∈ RDF.Image.terms q, t ∈ v.terms) ∧
      ∀ bs : List (Batch Raw), bs.map (fun b => b.1.val) = rows →
        bs.map (fun b => b.2.val) = List.range' 0 ds.length → Enumerated v ds bs ⦄ := by
  have step : remapDocuments localV maps ds ⦃ rows =>
      rows = ds.map (fun p => p.2.map (encode v.code)) ⦄ := by
    induction ds with
    | nil => simp [remapDocuments, RdfRefinement.Plan.each]
    | cons p ds ih =>
      rw [remapDocuments, RdfRefinement.Plan.each]
      apply Aeneas.Std.WP.spec_bind
        (RdfRefinement.Remap.encoded_rows (slots p (by simp)) p.2 (covered p (by simp)))
      rintro _ rfl
      apply Aeneas.Std.WP.spec_bind (ih (fun a ha => slots a (by simp [ha]))
        (fun a ha => covered a (by simp [ha])))
      rintro _ rfl
      exact (Aeneas.Std.WP.spec_ok _).mpr rfl
  apply Aeneas.Std.WP.spec_mono step
  rintro _ rfl
  constructor
  · intro q hq t ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hq
    obtain ⟨p, hp, hm⟩ := List.mem_flatMap.mp he
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hm
    exact (slots p hp t (covered p hp a ha t ht)).1
  · intro bs vals nums
    unfold Enumerated numbered
    refine Eq.trans (b := (ds.map (fun p => p.2.map (encode v.code))).zip
      (List.range' 0 ds.length)) (List.zip_of_prod (by rw [List.map_map]; exact vals)
        (by rw [List.map_map]; exact nums)) ?_
    symm
    apply List.zip_of_prod
    · rw [List.map_map, List.map_map]
      conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 ds]
      rw [List.map_map]
      rfl
    · rw [List.map_map, List.map_map]
      exact List.zipIdx_map_snd 0 ds

theorem numbered_exact (ds : Documents) (unique : (names ds).Nodup) :
    facts (numbered ds) =
      (occurrences ds).map (fun e => (e.2, (names ds).idxOf e.1)) := by
  unfold facts numbered occurrences
  rw [List.flatMap_map, List.map_flatMap]
  conv => rhs; arg 2; rw [← List.zipIdx_map_fst 0 ds]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  rintro ⟨doc, i⟩ mem
  obtain ⟨_, bound, atDoc⟩ := List.mem_zipIdx mem
  have hi : i < (names ds).length := by simpa [names] using bound
  have pos := unique.idxOf_getElem i hi
  simp only [names, List.getElem_map] at pos
  simp only [Nat.sub_zero] at atDoc
  simp only [List.map_map, Function.comp_def, atDoc, names, pos]

private theorem listed (ds : Documents) (e : RDF.Occurrence) (he : e ∈ occurrences ds) :
    e.1 ∈ names ds := by
  obtain ⟨⟨doc, qs⟩, hd, mem⟩ := List.mem_flatMap.mp he
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp mem
  exact List.mem_map.mpr ⟨_, hd, rfl⟩

variable {v : Vocabulary} {ds : Documents} {bs : List (Batch Raw)}

private theorem flat_facts (enumRows : Enumerated v ds bs) (unique : (names ds).Nodup) :
    (facts (bs.map batch)).map (Prod.map id UScalar.val) =
    (occurrences ds).map (fun e => (encode v.code e.2, (names ds).idxOf e.1)) := by
  calc
    _ = facts (bs.map (fun b => (b.1.val, b.2.val))) := by
      simp [facts, List.flatMap_map, List.map_flatMap, List.map_map, batch, Function.comp_def]
    _ = (facts (numbered ds)).map (Prod.map (encode v.code) id) := by
      rw [enumRows]
      simp [facts, List.flatMap_map, List.map_flatMap, List.map_map, Function.comp_def]
    _ = _ := by rw [numbered_exact ds unique, List.map_map]; rfl

def SourceColumns (v : Vocabulary) (ds : Documents) (qs : List Raw) (ids : List U32) : Prop :=
  qs = (seed ds).map (encode v.code) ∧
  ids.map UScalar.val = (occurrences ds).map (fun e => (names ds).idxOf e.1)

variable {I C : Type} {docs : source_ids.Items I (Batch Raw)} {batches : I → List (Batch Raw)}
    {col : source_ids.Columns C Raw} {data : C → List Raw} {ids : C → List U32}

theorem flatten_occurrences (iter : Stream docs batches) (law : ColumnLaw col data ids)
    (i : I) (c : C) (empty : data c = []) (noneYet : ids c = [])
    (room : width (batches i) ≤ Usize.max) (unique : (names ds).Nodup)
    (enumRows : Enumerated v ds (batches i)) :
    source_ids.flatten docs col i c ⦃ r => SourceColumns v ds (data r) (ids r) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (flatten_correct iter law i c empty noneYet room)
  rintro r ⟨qs, sources⟩
  rw [SourceColumns, qs, sources]
  have both := flat_facts enumRows unique
  constructor
  · simpa [List.map_map, Function.comp_def, seed] using congrArg (List.map Prod.fst) both
  · simpa [List.map_map, Function.comp_def] using congrArg (List.map Prod.snd) both

open CompileRows.Source (Entry Prepared derived key leKey)
open CompileRows (Row)

/-- The no-offset branch of source_statements. In particular, zip must
not discard either suffix. The theorem derives equality of lengths. -/
def explicitEntries (qs : List Raw) (ids : List U32) : List Entry :=
  (qs.zip ids).map (fun p => ⟨p.1.val, true, [p.2]⟩)

def ReadyForSort (v : Vocabulary) (ds : Documents) (qs : List Raw) (ids : List U32) : Prop :=
  qs = (seed ds).map (encode v.code) ∧ qs.length = ids.length ∧
  (∀ e ∈ occurrences ds, e.1 ∈ names ds) ∧
  ∀ (inferred : List Raw) (xs : List Entry),
    xs.Perm (explicitEntries qs ids ++ inferred.map derived) →
    (xs.map Row.quad).Pairwise leKey →
    Prepared v (names ds) (occurrences ds) (seed ds) inferred (explicitEntries qs ids) xs

private theorem exists_map {A B : Type} (f : A → B) (xs : List A) (P : B → Prop) :
    (∃ y ∈ xs.map f, P y) ↔ ∃ x ∈ xs, P (f x) := by
  constructor
  · rintro ⟨y, hy, h⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ⟨x, hx, h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨_, List.mem_map_of_mem hx, h⟩

theorem prepared_columns {qs : List Raw} {sources : List U32}
    (cols : SourceColumns v ds qs sources) : ReadyForSort v ds qs sources := by
  obtain ⟨eq, src⟩ := cols
  have len : qs.length = sources.length := by
    rw [eq]
    simpa [seed] using (congrArg List.length src).symm
  have pairs : (qs.zip sources).map (Prod.map id UScalar.val) =
      (occurrences ds).map (fun e => (encode v.code e.2, (names ds).idxOf e.1)) := by
    rw [← List.zip_map_right, src, eq, seed, List.map_map]
    exact (List.zip_of_prod (by rw [List.map_map]; rfl) (by rw [List.map_map]; rfl)).symm
  refine ⟨eq, len, listed ds, ?_⟩
  intro inferred xs perm order
  refine ⟨fun _ => Iff.rfl, ?_, ?_, ?_, perm, order⟩
  · have fst := congrArg (List.map Prod.fst) pairs
    simp only [List.map_map, Function.comp_def, Prod.map_fst, id] at fst
    have keys := congrArg (List.map Aeneas.Std.Array.val) fst
    simp only [explicitEntries, seed, List.map_map, Function.comp_def] at keys ⊢
    exact keys ▸ List.Perm.refl _
  · intro r hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    rfl
  · intro k d
    have rel := congrArg (fun ps => ∃ p ∈ ps, p.1.val = k ∧ p.2 = d) pairs
    simpa only [explicitEntries, exists_map, Prod.map_fst, Prod.map_snd, id,
      List.map_cons, List.map_nil, List.mem_singleton, eq_comm, key] using Iff.of_eq rel

/-- Compose actual flatten with the extracted remapper for rule-only
terms. Without an extension, prepared_columns applies to the first result
directly. No document membership premise is supplied by the caller. -/
theorem flatten_prepared (iter : Stream docs batches) (law : ColumnLaw col data ids)
    (i : I) (c : C) (empty : data c = []) (noneYet : ids c = [])
    (room : width (batches i) ≤ Usize.max) (unique : (names ds).Nodup)
    (enumRows : Enumerated v ds (batches i))
    (inside : ∀ q ∈ seed ds, ∀ t ∈ RDF.Image.terms q, t ∈ v.terms) :
    source_ids.flatten docs col i c ⦃ r =>
      ReadyForSort v ds (data r) (ids r) ∧
      ∀ dst mapping, RdfRefinement.Remap.Corresponds v dst mapping →
      RdfRefinement.Remap.rows mapping (data r) ⦃ changed =>
        ReadyForSort dst ds changed (ids r) ⦄ ⦄ := by
  apply Aeneas.Std.WP.spec_mono (flatten_occurrences iter law i c empty noneYet room unique enumRows)
  intro r cols
  refine ⟨prepared_columns cols, ?_⟩
  intro dst mapping h
  rw [cols.1]
  apply Aeneas.Std.WP.spec_mono (RdfRefinement.Remap.encoded_rows h _ inside)
  intro changed same
  exact prepared_columns ⟨same, cols.2⟩

open ontokiln_pack.v4 CompileRows.Source in
/-- The same sorted inputs discharge rdf_build's ordering premise and
suffice for compact_image. The adapter supplies only a sorted permutation,
without a separate assumption about the origin of any quad. -/
theorem compact_sources {A : Type} {adapter : compile_rows.Input A} {items : A → List Statement}
    {qs inferred : List Raw} {srcIds : List U32} {rs : List RDF.Datalog.Rule}
    (ops : Operations adapter items) (i : A) (c : compile_rows.Columns)
    (ready : ReadyForSort v ds qs srcIds)
    (success : RdfRefinement.Exact (seed ds) rs v.code qs .Done inferred)
    (cover : ∀ t, some t ∈ RDF.Datalog.domain (seed ds) rs → t ∈ v.terms)
    (perm : ((items i).map row).Perm (explicitEntries qs srcIds ++ inferred.map derived))
    (order : (((items i).map row).map Row.quad).Pairwise leKey)
    (q : c.quads.val = []) (f : c.flags.val = []) (o : c.offsets.val = []) (d : c.ids.val = [])
    (count : (items i).length + 1 ≤ Usize.max)
    (space : ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max) :
    ((items i).map Statement.quad).Perm (qs ++ inferred) ∧
    compile_rows.compact adapter i c ⦃ out => ∃ facts, RDF.Datalog.build (seed ds) rs = some facts ∧
      RDF.Image.Aligned UScalar.val ⟨v.terms, names ds⟩ (occurrences ds) facts (view out) ⦄ := by
  obtain ⟨initial, _, present, prepare⟩ := ready
  have h := prepare inferred _ perm order
  rw [initial] at success ⊢
  exact ⟨prepared_order _ h, compact_image ops i c success cover present h q f o d count space⟩

end SourceIds.Source
