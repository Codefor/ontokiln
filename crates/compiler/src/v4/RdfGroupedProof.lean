import crates.compiler.src.v4.IntervalProof
import crates.compiler.src.v4.RdfSourceProof

/-! Re-materializing an asserted Pack. Recover its grouped intervals from
Aligned, reassemble the IDs in row order and connect the extracted interval
calculation to source_statements and the next compact_image. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4
open scoped Aeneas
open RdfRefinement (Vocabulary encode)
open CompileRows CompileRows.Source
open RDF.Image
namespace SourceIds.Source.Grouped

abbrev Group := Fact × List U32

def seed (rows : List Group) := rows.map (fun p => p.1.quad)

def rebuild (rows : List Group) :=
  (rows.map (fun p : Group => Row.mk p.1.quad true p.2)).foldl (emit id) empty

/-- Exactly the two columns built by appending each slice and recording
the new total, starting with zero. The individual lists need no sorting. -/
theorem rebuild_layout (rows : List Group) :
    (rebuild rows).ids = rows.flatMap Prod.snd ∧
    (rebuild rows).offsets = (rows.map (fun p => p.2.length)).scanl (· + ·) 0 := by
  obtain ⟨_, _, ids, bounds⟩ := layout id empty
    (rows.map (fun p : Group => Row.mk p.1.quad true p.2))
  constructor
  · simpa [rebuild, empty, List.flatMap_map, Function.comp_def] using ids
  · unfold rebuild
    rw [bounds]
    cases rows <;> simp [empty, List.scanl, Function.comp_def]

/-- The grouper starts with offset 0 and appends the cumulative ID count.
Every successful pair of Rust indices selects exactly the original list. -/
theorem read_back (rows : List Group) (offsets : Slice U64)
    (stored : offsets.val.map UScalar.val = (rebuild rows).offsets)
    (room : (rebuild rows).ids.length ≤ Usize.max)
    (i : Usize) (g : Group) (atRow : rows[i.val]? = some g) :
    source_ids.interval offsets i ⦃ bounds =>
      bounds.1.val ≤ bounds.2.val ∧ bounds.2.val ≤ (rebuild rows).ids.length ∧
      ((rebuild rows).ids.drop bounds.1.val).take (bounds.2.val - bounds.1.val) = g.2 ⦄ := by
  have lookup : rangeAt (rebuild rows).offsets (rebuild rows).ids i.val = some g.2 :=
    source_slice id (rows.map (fun p : Group => Row.mk p.1.quad true p.2)) i.val
      ⟨g.1.quad, true, g.2⟩ (by simp [atRow])
  rw [← stored, rangeAt] at lookup
  cases lo : (offsets.val.map UScalar.val)[i.val]? with
  | none => simp [lo] at lookup
  | some start =>
    cases hi : (offsets.val.map UScalar.val)[i.val + 1]? with
    | none => simp [lo, hi] at lookup
    | some stop =>
      simp [lo, hi] at lookup
      obtain ⟨order, valid, exactIds⟩ := lookup
      apply Aeneas.Std.WP.spec_mono (grouped_interval offsets i lo hi order (Nat.le_trans valid room))
      rintro p ⟨a, b⟩
      rw [a, b]
      exact ⟨order, valid, exactIds⟩

private theorem gather (tab : Tables) (offsets : List Nat) (ids : List U32)
    (facts : List Fact) (start : Nat)
    (ok : ∀ i f, facts[i]? = some f → ∃ ds, rangeAt offsets ids (start+i) = some ds ∧
      (ds.map UScalar.val).Perm (store tab f).sources) :
    ∃ rows : List Group, rows.map Prod.fst = facts ∧
      (List.range' start facts.length).mapM (rangeAt offsets ids) = some (rows.map Prod.snd) ∧
      ∀ p ∈ rows, (p.2.map UScalar.val).Perm (store tab p.1).sources := by
  induction facts generalizing start with
  | nil => exact ⟨[], rfl, by simp, by simp⟩
  | cons f fs ih =>
    obtain ⟨ds, read, origins⟩ := ok 0 f rfl
    obtain ⟨rows, same, rest, rel⟩ := ih (start+1) (by
      intro i y hy
      rw [Nat.add_right_comm, Nat.add_assoc]
      exact ok (i+1) y (by simpa using hy))
    refine ⟨(f,ds) :: rows, by simp [same], ?_, ?_⟩
    · rw [Nat.add_zero] at read
      simp [List.range', List.mapM_cons, read, rest]
    · simpa using And.intro origins rel

def attach (quads : List Raw) (sources : List (List U32)) : List Entry :=
  (quads.zip sources).map (fun p => ⟨p.1.val, true, p.2⟩)

/-- For any remapped quads, reading the Rust bounds and taking that
slice constructs the very same row used by the sorting premise. -/
theorem statement_at (rows : List Group) (offsets : Slice U64)
    (stored : offsets.val.map UScalar.val = (rebuild rows).offsets)
    (room : (rebuild rows).ids.length ≤ Usize.max)
    (qs : List Raw) (same : qs.length = rows.length)
    (i : Usize) (q : Raw) (atQuad : qs[i.val]? = some q) :
    source_ids.interval offsets i ⦃ bounds =>
      bounds.1.val ≤ bounds.2.val ∧ bounds.2.val ≤ (rebuild rows).ids.length ∧
      (attach qs (rows.map Prod.snd))[i.val]? = some
        ⟨q.val, true, ((rebuild rows).ids.drop bounds.1.val).take (bounds.2.val - bounds.1.val)⟩ ⦄ := by
  have bound : i.val < rows.length := by
    rw [← same]
    exact (List.getElem?_eq_some_iff.mp atQuad).choose
  have atGroup := List.getElem?_eq_getElem bound
  apply Aeneas.Std.WP.spec_mono (read_back rows offsets stored room i _ atGroup)
  rintro _ ⟨ordered, limit, slice⟩
  refine ⟨ordered, limit, ?_⟩
  simp only [attach, List.getElem?_map, List.zip, List.getElem?_zipWith, atQuad, atGroup, slice, Option.map_some]

def Ready (v : Vocabulary) (docs : List String) (input : List RDF.Occurrence)
    (rows : List Group) (quads : List Raw) : Prop :=
  quads = (seed rows).map (encode v.code) ∧ quads.length = rows.length ∧
  ∀ (inferred : List Raw) (xs : List Entry),
    xs.Perm (attach quads (rows.map Prod.snd) ++ inferred.map derived) →
    (xs.map Row.quad).Pairwise leKey →
    Prepared v docs input (seed rows) inferred (attach quads (rows.map Prod.snd)) xs

variable {src : Vocabulary} {docs : List String} {input : List RDF.Occurrence}
    {closed : List RDF.Quad} {rows : List Group}

private theorem ready (v : Vocabulary)
    (same : ∀ q, q ∈ seed rows ↔ q ∈ input.map Prod.snd)
    (relation : ∀ p ∈ rows, (p.2.map UScalar.val).Perm ((RDF.sources input p.1.quad).map docs.idxOf)) :
    Ready v docs input rows ((seed rows).map (encode v.code)) := by
  have attached :
      attach ((seed rows).map (encode v.code)) (rows.map Prod.snd) =
        rows.map (fun p => (⟨key v p.1.quad, true, p.2⟩ : Entry)) := by
    simp only [attach, seed, List.map_map, List.zip_map']
    rfl
  refine ⟨rfl, by simp [seed], ?_⟩
  intro inferred xs perm order
  refine ⟨same, ?_, ?_, ?_, perm, order⟩
  · rw [attached, seed, List.map_map, List.map_map]
    exact List.Perm.refl _
  · rw [attached]
    intro r hr
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hr
    rfl
  · intro k d
    rw [attached]
    constructor
    · rintro ⟨r, mem, eq, found⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp mem
      obtain ⟨doc, hd, loc⟩ := List.mem_map.mp ((relation p hp).mem_iff.mp found)
      exact ⟨(doc, p.1.quad), ((RDF.sources_exact input _).2 doc).mp hd, eq, loc⟩
    · rintro ⟨⟨doc, q⟩, he, eq, loc⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((same q).mpr (List.mem_map.mpr ⟨_, he, rfl⟩))
      refine ⟨_, List.mem_map_of_mem hp, eq, (relation p hp).mem_iff.mpr ?_⟩
      exact List.mem_map.mpr ⟨doc, ((RDF.sources_exact input _).2 doc).mpr he, loc⟩

/-- The asserted-only entry condition on physical flags excludes every
inferred-only row. A quad may still have several asserting documents. -/
theorem regroup {cols : Output} (initial : List Raw)
    (aligned : Aligned UScalar.val ⟨src.terms, docs⟩ input closed cols)
    (asserted : ∀ b ∈ cols.flags, b = true)
    (copied : initial.map Aeneas.Std.Array.val = cols.quads) :
    (∀ e ∈ input, e.1 ∈ docs) ∧
    ∃ rows : List Group,
      intervals cols.offsets cols.ids initial.length = some (rows.map Prod.snd) ∧
      Ready src docs input rows initial ∧
      ∀ dst mapping, RdfRefinement.Remap.Corresponds src dst mapping →
        RdfRefinement.Remap.rows mapping initial ⦃ qs => Ready dst docs input rows qs ⦄ := by
  obtain ⟨cover, facts, perm, _, keys, flags, origins⟩ := aligned
  have known (f) (hf : f ∈ facts) := perm.mem_iff.mp hf
  have member (q) (hq : q ∈ input.map Prod.snd) :
      (⟨q, true, RDF.sources input q⟩ : Fact) ∈ facts := by
    apply perm.mem_iff.mpr
    rw [snapshot_exact]
    exact ⟨Or.inl hq, (decide_eq_true hq).symm, rfl⟩
  constructor
  · rintro ⟨doc, q⟩ he
    have inside := known _ (member q (List.mem_map.mpr ⟨_, he, rfl⟩))
    exact (cover.2 _ inside).2 doc (((RDF.sources_exact input q).2 doc).mpr he)
  obtain ⟨rows, first, read, grouped⟩ := gather _ _ _ facts 0 (by
    intro i f hf
    rw [Nat.zero_add]
    exact origins i f hf)
  have same : ∀ q, q ∈ seed rows ↔ q ∈ input.map Prod.snd := by
    intro q
    have view : seed rows = facts.map Fact.quad := by rw [← first, List.map_map]; rfl
    rw [view, List.mem_map]
    constructor
    · rintro ⟨f, hf, rfl⟩
      have flag := asserted f.asserted (by rw [flags]; exact List.mem_map_of_mem hf)
      have h := (snapshot_exact _ _ f).mp (known _ hf)
      exact of_decide_eq_true (h.2.1.symm.trans flag)
    · exact fun h => ⟨_, member _ h, rfl⟩
  have relation (p) (hp : p ∈ rows) :
      (p.2.map UScalar.val).Perm ((RDF.sources input p.1.quad).map docs.idxOf) := by
    have hf : p.1 ∈ facts := by rw [← first]; exact List.mem_map_of_mem hp
    rw [← ((snapshot_exact _ _ _).mp (known _ hf)).2.2]
    exact grouped p hp
  have init : initial = (seed rows).map (encode src.code) := by
    apply List.map_injective_iff.mpr (show Function.Injective
      (fun q : Raw => q.val.map UScalar.val) from fun a b eq =>
        Aeneas.Std.Array.ext a b (List.map_injective_iff.mpr
          (show Function.Injective (UScalar.val : U32 → Nat) from fun _ _ => UScalar.eq_of_val_eq) eq))
    rw [← copied, List.map_map, ← first, List.map_map] at keys
    refine Eq.trans keys ?_
    simp only [seed, List.map_map]
    apply List.map_congr_left
    intro p _
    exact (src.image_coordinates docs p.1).symm
  have count : initial.length = facts.length := by rw [init, ← first]; simp [seed]
  refine ⟨rows, by rw [intervals, count, List.range_eq_range']; exact read, ?_, ?_⟩
  · rw [init]
    exact ready src same relation
  · intro dst mapping correspond
    have inside (q) (hq : q ∈ seed rows) := (cover.2 _ (known _ (member _ ((same q).mp hq)))).1
    rw [init]
    apply Aeneas.Std.WP.spec_mono (RdfRefinement.Remap.encoded_rows correspond _ inside)
    rintro _ rfl
    exact ready dst same relation

open ontokiln_pack.v4 in
theorem compact_again {A : Type} {adapter : compile_rows.Input A} {items : A → List Statement}
    {qs inferred : List Raw} {rs : List RDF.Datalog.Rule}
    (ops : Operations adapter items) (i : A) (c : compile_rows.Columns)
    (listed : ∀ e ∈ input, e.1 ∈ docs)
    (prepared : Ready src docs input rows qs)
    (success : RdfRefinement.Exact (seed rows) rs src.code qs .Done inferred)
    (cover : ∀ t, some t ∈ RDF.Datalog.domain (seed rows) rs → t ∈ src.terms)
    (perm : ((items i).map row).Perm (attach qs (rows.map Prod.snd) ++ inferred.map derived))
    (order : (((items i).map row).map Row.quad).Pairwise leKey)
    (q : c.quads.val = []) (f : c.flags.val = []) (o : c.offsets.val = []) (d : c.ids.val = [])
    (count : (items i).length + 1 ≤ Usize.max)
    (space : ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max) :
    ((items i).map Statement.quad).Perm (qs ++ inferred) ∧
    compile_rows.compact adapter i c ⦃ out => ∃ facts,
      RDF.Datalog.build (seed rows) rs = some facts ∧
      Aligned UScalar.val ⟨src.terms, docs⟩ input facts (view out) ⦄ := by
  obtain ⟨initial, _, build⟩ := prepared
  have h := build inferred _ perm order
  rw [initial] at success ⊢
  exact ⟨prepared_order _ h, compact_image ops i c success cover listed h q f o d count space⟩

end SourceIds.Source.Grouped
