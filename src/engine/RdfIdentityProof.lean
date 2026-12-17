import crates.pack.src.v4.RdfIdentity
import src.engine.RdfKernelProof

/-! E1 on the original artifact. Reconstruct the two ID spaces from the
decoded body. The Rust UTF-8 loop is checked at the call site against the
independent byte model. JSON and the RDF spelling parser are external. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open Aeneas.Std.alloc.vec (Vec)
open scoped Aeneas
open RDF.Image RDF.Identity PackMatching PackMatching.Source PackBody.Source
namespace Lifecycle

def tables (parse : String → RDF.Term) (p : PackV4) : Tables :=
  ⟨p.terms.val.map parse, p.metadata.documents.val.map Document.document_id⟩

/-- Look up each physical source ID, retaining missing lookups as none.
The same permutation must witness the row, assertion flag and names. -/
def Named (parse : String → RDF.Term) (tab : Tables) (input : List RDF.Occurrence)
    (closed : List RDF.Quad) (p : PackV4) : Prop :=
  agrees tab (tables parse p) = true ∧
  replay tab (tables parse p) (snapshot input closed) = some (snapshot input closed) ∧
  ∃ facts : List Fact, facts.Perm (snapshot input closed) ∧
    (Storage.ofPack p).model.physical.map Delivery.columns = facts.map (Delivery.fields (tables parse p)) ∧
    ∀ (i : Nat) (f : Fact), facts[i]? = some f → ∃ ds : List U32,
      CompileRows.rangeAt (p.source_offsets.val.map UScalar.val) p.source_ids.val i = some ds ∧
      (ds.map fun d => (p.metadata.documents.val[d.val]?).map Document.document_id).Perm
        (f.origins.map some)

theorem named_sources {tab : Tables} {input closed} (p : PackV4) (spell : RDF.Term → String)
    (parse : String → RDF.Term) (back : ∀ t ∈ tab.terms, parse (spell t) = t)
    (words : p.terms.val = tab.terms.map spell)
    (docs : p.metadata.documents.val.map Document.document_id = tab.documents)
    (cover : Covers tab (snapshot input closed)) (delivered : Delivered tab input closed p) :
    Named parse tab input closed p := by
  have same : tables parse p = tab := by
    have terms : p.terms.val.map parse = tab.terms := by
      rw [words, List.map_map]
      exact List.map_congr_left (fun t ht => back t ht) |>.trans (List.map_id _)
    rw [tables, terms, docs]
  have agree := (agrees_iff _ _).mpr same
  obtain ⟨facts, perm, coords, origin⟩ := delivered.2
  refine ⟨agree, replay_exact _ _ _ cover agree, facts, perm, by rw [same, coords], ?_⟩
  intro i f atRow
  obtain ⟨ds, get, ids⟩ := origin i f atRow
  refine ⟨ds, get, ?_⟩
  have present := (cover.2 f (perm.mem_iff.mp (List.mem_of_getElem? atRow))).2
  have h := ids.map (fun i => tab.documents[i]?)
  have names : ((store tab f).sources.map fun i => tab.documents[i]?) = f.origins.map some := by
    rw [store, List.map_map]
    apply List.map_congr_left
    intro d hd
    have lt := List.idxOf_lt_length_iff.mpr (present d hd)
    simp only [Function.comp_apply, List.getElem?_eq_getElem lt, List.getElem_idxOf]
  rw [names, List.map_map, ← docs] at h
  simpa only [Function.comp_def, List.getElem?_map] using h

/-- Actual sections for any representable dictionary, including zero terms. -/
structure TextFits (words : List String) : Prop where
  nonempty : ∀ w ∈ words, 0 < (utf8 w).length
  count : (boundaries words).length ≤ Usize.max
  space : (words.map utf8).flatten.length ≤ Usize.max
  offsets : ∀ n ∈ boundaries words, n < 2^64

/-- Check only the total capacity, not one assumption per offset. -/
theorem text_fits (words : List String) (nonempty : ∀ w ∈ words, 0 < (utf8 w).length)
    (count : words.length + 1 ≤ Usize.max) (space : (words.map utf8).flatten.length ≤ Usize.max) :
    TextFits words := by
  have lengths (ws : List RDF.Wire.Bytes) (base : Nat) :
      (ends base ws).length = ws.length ∧ ∀ n ∈ ends base ws, n ≤ base + ws.flatten.length := by
    induction ws generalizing base with
    | nil => simp [ends]
    | cons w ws ih =>
      obtain ⟨len, bound⟩ := ih (base + w.length)
      simp only [ends, List.length_cons, len, List.mem_cons, List.flatten_cons, List.length_append]
      refine ⟨trivial, ?_⟩
      rintro n (rfl | h)
      · omega
      · have := bound n h
        omega
  obtain ⟨len, bound⟩ := lengths (words.map utf8) 0
  refine ⟨nonempty, by simpa [boundaries, len] using count, space, ?_⟩
  intro n hn
  rcases List.mem_cons.mp hn with rfl | h
  · decide
  · have cap : Usize.max < 2^64 := by
      rcases Usize.bounds_eq with h | h <;> simp [h, U32.max_eq, U64.max_eq]
    have le : n ≤ (words.map utf8).flatten.length := by simpa using bound n h
    exact Nat.lt_of_le_of_lt (le.trans space) cap

def termOffsets (words : List String) (fits : TextFits words) : Slice U64 :=
  Slice.from ((boundaries words).map fun n => ⟨BitVec.ofNat 64 n⟩)
    (by rw [List.length_map]; exact fits.count)

def termBytes (words : List String) (fits : TextFits words) : Slice U8 :=
  Slice.from ((words.map utf8).flatten.map fun b => ⟨b.toBitVec⟩)
    (by rw [List.length_map]; exact fits.space)

def readTerms (offsets : List U64) (bytes : List U8) :=
  unpack (offsets.map UScalar.val) (bytes.map fun b => UInt8.ofBitVec b.bv)

theorem read_terms (words : List String) (fits : TextFits words) :
    readTerms (termOffsets words fits).val (termBytes words fits).val = some words := by
  have exactOffsets : (termOffsets words fits).val.map UScalar.val = boundaries words := by
    rw [termOffsets, Slice.from_val, List.map_map]
    conv => rhs; rw [← List.map_id (boundaries words)]
    apply List.map_congr_left
    intro n hn
    exact (BitVec.toNat_ofNat n 64).trans (Nat.mod_eq_of_lt (fits.offsets n hn))
  simp [readTerms, exactOffsets, termBytes, List.map_map, Function.comp_def, unpack_exact words fits.nonempty]

/-- No original Pack is an argument. Build the actual Rust constructor
arguments from the same decoded fields, after UTF-8 and JSON decoding. -/
def readPack (json : List U8 → Option Metadata) (d : body.Decoded) : Option (Result PackV4) := do
  let words ← readTerms d.offsets.val d.strings.val
  let metadata ← json d.metadata.val
  if h : words.length ≤ Usize.max then
    return PackV4.assemble (Vec.from words h)
      ⟨d.quads, ⟨d.bitmap⟩, d.source_offsets, d.source_ids⟩ d.spo d.pos d.osp metadata
  else none

theorem reassemble (p : PackV4) (fit : TextFits p.terms.val)
    (json : List U8 → Option Metadata) (data : Slice U8)
    (metadata : json data.val = some p.metadata) :
    PackV4.fact_columns p ⦃ b => ∀ d, decoded d = fields (sections p b
      (termOffsets p.terms.val fit) (termBytes p.terms.val fit) data) →
      readPack json d = some (.ok p) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (restore_fields p)
  intro b borrow d same
  have copy := (borrow (termOffsets _ fit) (termBytes _ fit) data).2 d same
  simp only [decoded, fields, sections, PackBody.Fields.mk.injEq] at same
  obtain ⟨offsets, strings, _, _, _, _, _, _, _, bytes⟩ := same
  simp only [reopen, PackV4.assemble, Aeneas.Std.WP.spec_ok] at copy
  simp [readPack, offsets, strings, read_terms, bytes, metadata, PackV4.assemble, copy]

/-- Use the very columns returned by Finish. For the producer, spellings
and document IDs come from the specified inputs. For the reader the only
external decoding premise here is JSON on the saved metadata. -/
def NamedShipment (ps : List ontokiln_compiler.v4_materialize.Program) (k : Slice U8)
    (seed : List PackBody.Source.Quad) (tab : Tables) (input : List RDF.Occurrence)
    (closed : List RDF.Quad) (c : compile_rows.Columns) : Prop :=
  ∀ (spell : RDF.Term → String) (parse : String → RDF.Term)
    (_back : ∀ t ∈ tab.terms, parse (spell t) = t)
    (terms : Vec String) (metadata : Metadata)
    (_words : terms.val = tab.terms.map spell)
    (_docs : metadata.documents.val.map Document.document_id = tab.documents)
    (fits : TextFits terms.val) (json : List U8 → Option Metadata)
    (data : Slice U8) (_metaBack : json data.val = some metadata),
    bitmap.build c.flags.slice ⦃ bytes => ∀ s pos o,
      PackV4.assemble terms ⟨c.quads, bytes, c.offsets, c.ids⟩ s pos o metadata ⦃ pack =>
        Named parse tab input closed pack ∧ Observed (tables parse pack) input closed pack ∧
        PackV4.fact_columns pack ⦃ b =>
          let f := sections pack b (termOffsets terms.val fits) (termBytes terms.val fits) data
          Handoff ps k seed f pack fun loaded =>
            Named parse tab input closed loaded ∧ Observed (tables parse loaded) input closed loaded ∧
            ∀ d, decoded d = fields f → readPack json d = some (.ok loaded) ⦄ ⦄ ⦄

theorem ship_named {ps k seed} {tab : Tables} {input closed} (c : compile_rows.Columns)
    (aligned : Aligned UScalar.val tab input closed (CompileRows.Source.view c))
    (shipped : Ships ps k seed tab input closed c) :
    NamedShipment ps k seed tab input closed c := by
  intro spell parse back terms metadata words docs fits json data metaBack
  apply Aeneas.Std.WP.spec_mono shipped
  intro bytes assemble s pos o
  apply Aeneas.Std.WP.spec_mono (assemble terms s pos o metadata)
  rintro p ⟨rfl, rfl, obs, save⟩
  have named := named_sources p spell parse back words docs aligned.1 obs.1
  have seen : Observed (tables parse p) input closed p := by
    rw [(agrees_iff _ _).mp named.1]
    exact obs
  have reads := reassemble p fits json data metaBack
  refine ⟨named, seen, Aeneas.Std.WP.spec_mono
    (Aeneas.Std.WP.spec_and save (Aeneas.Std.WP.spec_and (restore_fields p) reads)) ?_⟩
  rintro b ⟨write, borrow, read⟩
  obtain ⟨saved, _⟩ := write (termOffsets _ fits) (termBytes _ fits) data
  have copy := (borrow (termOffsets _ fits) (termBytes _ fits) data).2
  refine @handoff ps k seed _ p _ (@saved) ?_ copy
  exact ⟨named, seen, read⟩

/-- Consume the successful kernel continuation once, before compaction.
Neither the snapshot nor the numerical source relation is a premise. -/
theorem finish_named {v qs rs ps inferred} (finish : Finish v qs rs ps inferred)
    {docs input} (xs : List Statement)
    (origin : Sources v docs input qs (xs.map CompileRows.Source.row))
    {A : Type} {adapter : compile_rows.Input A} {items : A → List Statement}
    (ops : CompileRows.Source.Operations adapter items)
    (i : A) (c : compile_rows.Columns)
    (moves : RowTransfer.Source.ByKey compile_rows.statement_key (records xs inferred) (items i))
    (q : c.quads.val = []) (f : c.flags.val = []) (o : c.offsets.val = []) (ids : c.ids.val = [])
    (count : (items i).length + 1 ≤ Usize.max)
    (space : ((items i).flatMap (fun s => s.sources.val)).length ≤ Usize.max) :
    compile_rows.compact adapter i c ⦃ cols => ∃ facts, RDF.Datalog.build qs rs = some facts ∧
      NamedShipment ps v.tags (qs.map (RdfRefinement.encode v.code)) ⟨v.terms, docs⟩ input facts cols ⦄ := by
  apply Aeneas.Std.WP.spec_mono (finish xs origin ops i c moves q f o ids count space)
  rintro cols ⟨facts, built, aligned, shipped⟩
  exact ⟨facts, built, ship_named cols aligned shipped⟩

end Lifecycle
