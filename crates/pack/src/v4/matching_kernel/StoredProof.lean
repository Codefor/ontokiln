import crates.pack.src.v4.matching_kernel.RdfQueryProof
import crates.pack.src.v4.matching_kernel.BitmapProof
import crates.pack.src.v4.RdfColumns

/-! Consume the shared output of compaction. The Vec fields in an original
or restored Pack must be the four fields transferred by the adapter. No
index, query, assertion or document result is assumed. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas
namespace PackMatching.Source
open RDF.Image Delivery RDF.Validation

private theorem digit_val (q : RawQuad) (i : Nat) :
    (digit q i).val = (q.val.map UScalar.val)[i]?.getD 0 := by
  rw [List.getElem?_map]
  unfold digit
  cases q.val[i]? <;> rfl

private theorem physical_fields (tab : Tables) (facts : List Fact)
    (s : Storage) (flags : Slice Bool)
    (coords : s.quads.val.map (fun q => q.val.map UScalar.val) = facts.map (coordinates tab))
    (bits : flags.val = facts.map Fact.asserted)
    (enc : AssertionBitmap.Encoded flags s.bitmap.val
      (AssertionBitmap.byteCount flags.val.length)) :
    s.model.physical.map columns = facts.map (fields tab) := by
  have len : s.quads.val.length = facts.length := by
    simpa using congrArg List.length coords
  apply List.ext_getElem
  · simp [Storage.model, len]
  intro i hi hj
  have iq : i < s.quads.val.length := by simpa [Storage.model] using hi
  have hf : i < facts.length := by simpa using hj
  have atQuad : s.quads.val[i].val.map UScalar.val = coordinates tab facts[i] := by
    simpa only [List.getElem?_map, List.getElem?_eq_getElem iq, List.getElem?_eq_getElem hf,
      Option.map_some, Option.some.injEq] using congrArg (fun l => l[i]?) coords
  have bit := AssertionBitmap.generated_flags flags s.bitmap enc i
  simp [Storage.model, rowAt, columns, decodeQuad, word, bit, AssertionBitmap.flag, bits,
    List.getElem?_eq_getElem iq, List.getElem?_eq_getElem hf, digit_val, atQuad, coordinates,
    fields, store]

/-- The order witnessing Stored also witnesses the source check. -/
def Delivered (tab : Tables) (input : List RDF.Occurrence) (closed : List RDF.Quad)
    (pack : PackV4) : Prop :=
  let physical := (Storage.ofPack pack).model.physical
  Stored tab input closed physical ∧
    ∃ facts, facts.Perm (snapshot input closed) ∧ physical.map columns = facts.map (fields tab) ∧
      Origins UScalar.val tab facts (pack.source_offsets.val.map UScalar.val) pack.source_ids.val

theorem bitmap_delivery {tab : Tables} {input : List RDF.Occurrence} {closed : List RDF.Quad}
    (c : CompileRows.Columns (List U32) U32) (flags : Slice Bool)
    (aligned : Aligned UScalar.val tab input closed c) (flagCopy : flags.val = c.flags) :
    bitmap.build flags ⦃ bytes => ∀ pack : PackV4,
      Attached c bytes.val (pack.quads.val.map (·.val)) pack.asserted.val
        (pack.source_offsets.val.map UScalar.val) pack.source_ids.val →
      Delivered tab input closed pack ∧
      ∀ v, ontokiln_pack.v4.matching.PackV4.index_integrity pack = .ok .Valid →
      runUnion pack none none none v ⦃ ts =>
        let seen := ts.map (RdfRows.decode (dictionary tab))
        let expected := RDF.unionGraph (input.map Prod.snd) closed (RdfRows.view (decodeView v))
        seen.Perm expected ∧
        (∀ ps initial cols unique, (defaultAnswers seen ps initial cols unique).Perm
          (defaultAnswers expected ps initial cols unique)) ∧
        (∀ x path, (RDF.Paths.values seen x path).Perm (RDF.Paths.values expected x path)) ∧
        (∀ x path lo hi, shape (some path) [cardinality lo hi] seen x =
          shape (some path) [cardinality lo hi] expected x) ⦄ ⦄ := by
  obtain ⟨cover, facts, perm, _, coords, bits, origins⟩ := aligned
  apply Aeneas.Std.WP.spec_mono (AssertionBitmap.build_correct flags)
  rintro bytes enc pack ⟨qs, bitmapEq, offsets, ids⟩
  have same := physical_fields tab facts (Storage.ofPack pack) flags
    (by
      rw [← qs, List.map_map] at coords
      simpa only [Storage.ofPack, alloc.vec.Vec.deref, Slice.from_val, Function.comp_def] using coords)
    (flagCopy.trans bits) (by
      simpa [Storage.ofPack, alloc.vec.Vec.deref, bitmapEq] using enc)
  have stored : Stored tab input closed (Storage.ofPack pack).model.physical := by
    unfold Stored
    rw [same]
    exact perm.map _
  refine ⟨⟨stored, facts, perm, same, ?_⟩, fun v accepted =>
    rdf_observations pack v tab input closed accepted cover stored⟩
  rw [offsets, ids]
  exact origins

end PackMatching.Source
