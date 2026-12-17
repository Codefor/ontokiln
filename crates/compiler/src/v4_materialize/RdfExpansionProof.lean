import crates.compiler.src.v4_materialize.ExpansionProof
import crates.compiler.src.v4.RdfRemapProof

/-! From the actual old-to-new writes of expand_terms to the slice consumed
by remap_quad. The external spelling codec is only used on input terms and
canonical strings in the two streams. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open RdfRefinement (Vocabulary)
open scoped Aeneas
namespace Expansion.Source

theorem dictionary_image {out : Expanded String} {tag : String → U8} {extra : List String}
    (old : Vocabulary) (spell : RDF.Term → String) (parse : String → RDF.Term)
    (restore : ∀ t ∈ old.terms, parse (spell t) = t)
    (canon : ∀ s ∈ extra, spell (parse s) = s)
    (fits : old.terms.length + extra.length < RDF.Image.defaultId)
    (done : Built tag (old.terms.map spell) extra out) :
    ∃ dst : Vocabulary, dst.terms = out.words.val.map parse ∧ dst.terms.Nodup ∧ dst.terms.map spell = out.words.val ∧
      (∀ s ∈ extra, parse s ∈ dst.terms) ∧
      out.mapping.val = old.terms.map dst.number ∧
      RdfRefinement.Remap.Corresponds old dst out.mapping.slice := by
  obtain ⟨perm, ordered, mapping⟩ := ranks done
  let dst : Vocabulary := ⟨out.words.val.map parse, by
    rw [List.length_map, perm.length_eq, List.length_append, List.length_map]
    exact fits⟩
  have back (s) (hs : s ∈ out.words.val) : spell (parse s) = s := by
    rcases List.mem_append.mp (perm.mem_iff.mp hs) with orig | fresh
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp orig
      rw [restore t ht]
    · exact canon s fresh
  have unique : out.words.val.Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact ordered.imp (fun h => _root_.Std.ne_of_lt h)
  have nd : dst.terms.Nodup := unique.map_on
    (fun a ha b hb eq => (back a ha).symm.trans ((congrArg spell eq).trans (back b hb)))
  have mem (t) (ht : t ∈ old.terms) : spell t ∈ out.words.val :=
    perm.mem_iff.mpr (List.mem_append_left _ (List.mem_map_of_mem ht))
  have sub : old.terms ⊆ dst.terms := by
    intro t ht
    exact List.mem_map.mpr ⟨_, mem t ht, restore t ht⟩
  have written : out.mapping.val = old.terms.map dst.number := by
    apply List.map_injective_iff.mpr (show Function.Injective (UScalar.val : U32 → Nat) from fun _ _ => UScalar.eq_of_val_eq)
    rw [mapping, List.map_map, List.map_map]
    apply List.map_congr_left
    intro t ht
    have bound := List.idxOf_lt_length_iff.mpr (mem t ht)
    have ok : out.words.val.idxOf (spell t) < dst.terms.length := by
      simpa [dst] using bound
    have atWord : dst.terms[out.words.val.idxOf (spell t)] = t := by
      simp [dst, List.getElem_idxOf, restore t ht]
    exact ((congrArg (List.idxOf · dst.terms) atWord).symm.trans
      (nd.idxOf_getElem _ ok)).symm.trans (dst.number_val t).symm
  refine ⟨dst, rfl, nd, ?_, ?_, written, ?_⟩
  · change (out.words.val.map parse).map spell = _
    rw [List.map_map]
    conv => rhs; rw [← List.map_id (l := out.words.val)]
    exact List.map_congr_left (fun s hs => back s hs)
  · intro s hs
    exact List.mem_map_of_mem (perm.mem_iff.mpr (List.mem_append_right _ hs))
  · intro t ht
    change t ∈ dst.terms ∧ out.mapping.val[(old.number t).val]? = _
    rw [written]
    simpa only [RdfRefinement.Remap.dictionary, Slice.from_val] using
      (RdfRefinement.Remap.extension old dst sub t ht)

theorem dictionary {out : Expanded String} {tag : String → U8} {extra : List String}
    (old : Vocabulary) (spell : RDF.Term → String) (parse : String → RDF.Term)
    (restore : ∀ t ∈ old.terms, parse (spell t) = t)
    (canon : ∀ s ∈ extra, spell (parse s) = s)
    (fits : old.terms.length + extra.length < RDF.Image.defaultId)
    (done : Built tag (old.terms.map spell) extra out) :
    ∃ dst : Vocabulary, dst.terms.Nodup ∧ dst.terms.map spell = out.words.val ∧
      (∀ s ∈ extra, parse s ∈ dst.terms) ∧
      out.mapping.val = old.terms.map dst.number ∧
      RdfRefinement.Remap.Corresponds old dst out.mapping.slice := by
  obtain ⟨dst, _, rest⟩ := dictionary_image old spell parse restore canon fits done
  exact ⟨dst, rest⟩

end Expansion.Source
