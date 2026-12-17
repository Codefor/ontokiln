import src.engine.ApiProof
import crates.pack.src.v4.matching_kernel.ColumnsProof

/-! Keep the same physical Pack across construction, wire encode/decode
and publication. The terms and metadata arguments on reassembly model
the external UTF-8 / JSON round trip. No equality of fact arrays, indexes
or bitmaps is required of the reader. -/
open Aeneas Aeneas.Std ontokiln_pack.v4 ontokiln_compiler.v4_materialize
open Aeneas.Std.alloc.vec (Vec)
open scoped Aeneas
open PackMatching PackMatching.Source RDF.Image RDF.Validation
open PackBody PackBody.Source ontokiln.engine.publication
namespace Lifecycle

def Observed (tab : Tables) (input : List RDF.Occurrence) (closed : List RDF.Quad)
    (pack : PackV4) : Prop :=
  Delivered tab input closed pack ∧
  ∀ v, ontokiln_pack.v4.matching.PackV4.index_integrity pack = .ok .Valid →
    runUnion pack none none none v ⦃ ts =>
      let seen := ts.map (RdfRows.decode (PackMatching.Delivery.dictionary tab))
      let expected := RDF.unionGraph (input.map Prod.snd) closed (RdfRows.view (decodeView v))
      seen.Perm expected ∧
      (∀ ps initial cols unique, (defaultAnswers seen ps initial cols unique).Perm
        (defaultAnswers expected ps initial cols unique)) ∧
      (∀ x path, (RDF.Paths.values seen x path).Perm (RDF.Paths.values expected x path)) ∧
      (∀ x path lo hi, shape (some path) [cardinality lo hi] seen x =
        shape (some path) [cardinality lo hi] expected x) ⦄

def sections (p : PackV4) (b : Borrowed) (offsets : Slice U64)
    (strings metadata : Slice U8) : body.Fields :=
  ⟨offsets, strings, b.quads, b.asserted, p.spo.slice, p.pos.slice, p.osp.slice,
    b.source_offsets, b.source_ids, metadata⟩

def reopen (p : PackV4) (d : body.Decoded) :=
  PackV4.assemble p.terms ⟨d.quads, ⟨d.bitmap⟩, d.source_offsets, d.source_ids⟩
    d.spo d.pos d.osp p.metadata

theorem restore_fields (p : PackV4) :
    PackV4.fact_columns p ⦃ b => ∀ offsets strings metadata,
      let f := sections p b offsets strings metadata
      f.quads.val = p.quads.val ∧
      ∀ d, decoded d = fields f → reopen p d ⦃ loaded => loaded = p ⦄ ⦄ := by
  cases p
  simp only [PackV4.fact_columns, Aeneas.Std.WP.spec_ok, sections, decoded, fields,
    PackBody.Fields.mk.injEq, reopen, PackV4.assemble, PackV4.mk.injEq, Vec.deref, Slice.from_val]
  intro offsets strings metadata
  refine ⟨trivial, ?_⟩
  rintro d ⟨_,_,q,b,s,p,o,u,i,_⟩
  exact ⟨trivial, Vec.ext _ _ q, Vec.ext _ _ b, Vec.ext _ _ s, Vec.ext _ _ p,
    Vec.ext _ _ o, Vec.ext _ _ u, Vec.ext _ _ i, trivial⟩

/-- The same decode result both supplies the physical Pack and reaches
the Engine publication gate. This is restricted to the original bytes. -/
def Handoff (p : List Program) (k : Slice U8) (seed : List PackBody.Source.Quad) (f : body.Fields)
    (pack : PackV4) (observePack : PackV4 → Prop) : Prop :=
  ∀ {W R E P O S : Type} {writer : body.Writer W} {out : W → List U8}
    {reader : body.Reader R E} {rest : R → List U8}
    {gate : Reader O P E} {marked : P → Bool} {init : P → O} {err : E}
    (restore : Logical → P) (observe : O → Logical) (stats : S) (w : W),
    Publication.Source.Adapter gate marked init err →
    (∀ x, observe (init (restore x)) = x) →
    marked (restore (fields f)) = true →
    out w = [] → valid (fields f) → fits (fields f) →
    Writes writer v4Format out (encode v4Format (fields f)) → Reads reader v4Format rest →
    (∀ (r : R) (t q s l m : Usize), rest r = dataBytes v4Format (fields f) →
      t.val = f.offsets.val.length - 1 → q.val = f.quads.val.length →
      s.val = f.source_ids.val.length → l.val = f.strings.val.length →
      m.val = f.metadata.val.length → reader.check r t q s l m ⦃ u => u = .Ok () ⦄) →
    built gate (.Ok (restore (fields f), stats)) ⦃ b =>
      ∃ original, b = .Ok (original, stats) ∧ observe original = fields f ∧
      body.encode writer w f ⦃ z => ∀ input, rest input = out z →
        body.decode reader input ⦃ d => ∃ v, d.1 = .Ok v ∧ rest d.2 = [] ∧
          decoded v = fields f ∧
          reopen pack v ⦃ restored => restored = pack ∧ observePack restored ∧
            publish gate (.Ok (restore (decoded v))) ⦃ a =>
              ∃ loaded, a = .Ok loaded ∧ observe loaded = observe original ∧
                RuleSaturation.Least p k seed (observe loaded).quads ⦄ ⦄ ⦄ ⦄ ⦄

theorem handoff {p k seed f pack} {obs : PackV4 → Prop}
    (saved : Saved p k seed f) (original : obs pack)
    (copy : ∀ d, decoded d = fields f → reopen pack d ⦃ loaded => loaded = pack ⦄) :
    Handoff p k seed f pack obs := by
  intro W R E P O S writer out reader rest gate marked init err
    restore observe stats w adapter view flag empty valid fits write read checked
  apply Aeneas.Std.WP.spec_mono
    (saved restore observe stats w adapter view flag empty valid fits write read checked)
  rintro b ⟨engine, builtOk, fieldsOk, encoded⟩
  refine ⟨engine, builtOk, fieldsOk, ?_⟩
  apply Aeneas.Std.WP.spec_mono (Aeneas.Std.WP.spec_and encoded
    (roundtrip f w empty valid fits write read checked))
  rintro z ⟨next, logical⟩ input same
  apply Aeneas.Std.WP.spec_mono (Aeneas.Std.WP.spec_and (next input same) (logical input same))
  rintro d ⟨⟨v, success, exhausted, publishOk⟩, ⟨u, other, eq, _⟩⟩
  rw [success] at other
  cases other
  refine ⟨v, success, exhausted, eq, Aeneas.Std.WP.spec_mono (copy v eq) ?_⟩
  rintro _ rfl
  exact ⟨rfl, original, publishOk⟩

def Ships (p : List Program) (k : Slice U8) (seed : List PackBody.Source.Quad)
    (tab : Tables) (input : List RDF.Occurrence) (closed : List RDF.Quad)
    (c : compile_rows.Columns) : Prop :=
  bitmap.build c.flags.slice ⦃ bytes => ∀ terms s pos o metadata,
    PackV4.assemble terms ⟨c.quads, bytes, c.offsets, c.ids⟩ s pos o metadata ⦃ pack =>
      pack.terms = terms ∧ pack.metadata = metadata ∧ Observed tab input closed pack ∧
      PackV4.fact_columns pack ⦃ b => ∀ offsets strings json,
        let f := sections pack b offsets strings json
        Saved p k seed f ∧ Handoff p k seed f pack (Observed tab input closed) ⦄ ⦄ ⦄

theorem ship {p k seed tab input closed} (c : compile_rows.Columns)
    (aligned : Aligned UScalar.val tab input closed (CompileRows.Source.view c))
    (save : ∀ f : body.Fields, f.quads.val = c.quads.val → Saved p k seed f) :
    Ships p k seed tab input closed c := by
  apply Aeneas.Std.WP.spec_mono (bitmap_delivery _ c.flags.slice aligned rfl)
  intro bytes deliver terms s pos o metadata
  apply Aeneas.Std.WP.spec_mono
    (assemble_exact terms ⟨c.quads, bytes, c.offsets, c.ids⟩ s pos o metadata)
  rintro pack ⟨same, termsOk, _, _, _, metaOk⟩
  simp only [contents, RowTransfer.payload, Prod.mk.injEq] at same
  obtain ⟨qs, bits, offsets, ids⟩ := same
  have obs : Observed tab input closed pack :=
    deliver pack ⟨congrArg _ qs, bits, offsets, ids⟩
  refine ⟨termsOk, metaOk, obs, Aeneas.Std.WP.spec_mono (restore_fields pack) ?_⟩
  intro b fieldsOk off strings json
  obtain ⟨rows, copy⟩ := fieldsOk off strings json
  have saved : Saved p k seed (sections pack b off strings json) := save _ (rows.trans qs)
  exact ⟨saved, handoff saved obs copy⟩

end Lifecycle
