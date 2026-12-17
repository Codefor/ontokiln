import crates.pack.src.v4.matching_kernel.UnionProof
import crates.pack.src.v4.RdfDelivery

/-! The Rust input to the SPARQL default graph and SHACL is a set of
decoded triples. Compare the independent observations for any physical
enumeration. This is not a translation of the external query optimizer. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas
namespace PackMatching.Source
open RDF.Image RDF.Algebra RDF.Validation

def defaultAnswers (g : List RDF.Triple) (ps : List Pattern) (initial : Bag)
    (cols : List String) (unique : Bool) :=
  select (bgp ⟨g, []⟩ ps initial) cols unique

theorem rdf_observations (pack : ontokiln_pack.v4.PackV4) (v : matching_kernel.View)
    (tab : Tables) (input : List RDF.Occurrence) (closed : List RDF.Quad)
    (accepted : ontokiln_pack.v4.matching.PackV4.index_integrity pack = .ok .Valid)
    (cover : Covers tab (snapshot input closed))
    (stored : Delivery.Stored tab input closed (Storage.ofPack pack).model.physical) :
    runUnion pack none none none v ⦃ ts =>
      let seen := ts.map (RdfRows.decode (Delivery.dictionary tab))
      let expected := RDF.unionGraph (input.map Prod.snd) closed (RdfRows.view (decodeView v))
      seen.Perm expected ∧
      (∀ ps initial cols unique,
        (defaultAnswers seen ps initial cols unique).Perm (defaultAnswers expected ps initial cols unique)) ∧
      (∀ x path, (RDF.Paths.values seen x path).Perm (RDF.Paths.values expected x path)) ∧
      (∀ x path lo hi, shape (some path) [cardinality lo hi] seen x =
        shape (some path) [cardinality lo hi] expected x) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (rdf_union_after_acceptance pack v _ accepted
    (Delivery.faithful cover stored))
  rintro ts ⟨nd, members⟩
  have perm := (List.perm_ext_iff_of_nodup nd
    (RDF.union_exact (input.map Prod.snd) closed (RdfRows.view (decodeView v))).1).mpr
      (fun t => (members t).trans (Delivery.graph cover stored _ _))
  refine ⟨perm, Delivery.query_perm perm, Delivery.path_perm perm, ?_⟩
  intro x path lo hi
  simp [shape, cardinality, (Delivery.path_perm perm x path).length_eq]

end PackMatching.Source
