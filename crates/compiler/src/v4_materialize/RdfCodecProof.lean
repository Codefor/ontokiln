import crates.compiler.src.v4_materialize.RdfBindingProof
import crates.pack.src.v4.RdfImage

/-! From an enumerated dictionary of parsed terms to the exact IDs and
tag slice consumed by the extracted filter and saturation code. Ordering
is arbitrary. No assumption about injectivity of the resulting codes. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RDF.Datalog

namespace RdfRefinement

structure Vocabulary where
  terms : List RDF.Term
  fits : terms.length < RDF.Image.defaultId

namespace Vocabulary

def number (v : Vocabulary) (t : RDF.Term) : U32 :=
  U32.ofNatCore (v.terms.idxOf t) (by
    have h := List.idxOf_le_length (a := t) (l := v.terms)
    have f := v.fits
    change v.terms.length < 4294967295 at f
    change v.terms.idxOf t < 4294967296
    omega)

def code (v : Vocabulary) : Code
  | none => RuleHead.defaultGraph
  | some t => v.number t

def tag : RDF.Term → U8
  | .resource (.iri _) => 73#u8
  | .resource (.blank ..) => 66#u8
  | .literal _ => 76#u8
  | .triple .. => 84#u8

def tags (v : Vocabulary) : Slice U8 :=
  Slice.from (v.terms.map tag) (by
    rw [List.length_map]
    have f : v.terms.length < 4294967295 := v.fits
    scalar_tac)

def read (v : Vocabulary) (id : U32) : Option Value :=
  if id = RuleHead.defaultGraph then some none else v.terms[id.val]?.map some

theorem number_val (v : Vocabulary) (t : RDF.Term) :
    (v.number t).val = v.terms.idxOf t := U32.ofNatCore_val_eq _

private theorem below (v : Vocabulary) (t : RDF.Term) (h : t ∈ v.terms) :
    v.number t ≠ RuleHead.defaultGraph := by
  have lt := Nat.lt_trans (List.idxOf_lt_length_iff.mpr h) v.fits
  intro eq
  rw [← number_val, eq] at lt
  exact absurd lt (by decide)

theorem read_code (v : Vocabulary) (x : Value) (hx : ∀ t, x = some t → t ∈ v.terms) :
    v.read (v.code x) = some x := by
  cases x with
  | none => simp [read, code]
  | some t =>
    have h := hx t rfl
    simp [read, code, v.below t h, number_val,
      List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h), List.getElem_idxOf]

theorem codec (v : Vocabulary) (d : List Value)
    (cover : ∀ t, some t ∈ d → t ∈ v.terms) : Codec d v.tags v.code := by
  refine ⟨rfl, ?_, ?_⟩
  · intro x hx y hy eq
    have back (z : Value) (hz : z ∈ d) :=
      v.read_code z (fun t h => cover t (h ▸ hz))
    exact Option.some.inj ((back x hx).symm.trans ((congrArg v.read eq).trans (back y hy)))
  · intro x hx k
    cases x with
    | none =>
      have small : (v.terms.map tag).length ≤ RuleHead.defaultGraph.val := by
        rw [List.length_map]
        exact Nat.le_of_lt v.fits
      have absent : MaterializationFilters.tagOf v.tags (v.code none) = 68#u8 := by
        simp [MaterializationFilters.tagOf, code, tags, List.getElem?_eq_none small]
      rw [absent]
      cases k <;> simp [kind, MaterializationFilters.decode, MaterializationFilters.Holds, holds]
    | some t =>
      have h := cover t hx
      have correct : MaterializationFilters.tagOf v.tags (v.code (some t)) = tag t := by
        simp [MaterializationFilters.tagOf, code, tags, number_val,
          List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr h), List.getElem_idxOf]
      rw [correct]
      rcases t with (_ | _) | _ | _ <;> cases k <;>
        simp [kind, MaterializationFilters.decode, MaterializationFilters.Holds, tag, holds]

/-- All dictionaries need the seed and program constants, including
constants occurring only in a head. Use a concrete table to witness coverage. -/
def active (seed : List RDF.Quad) (rs : List Rule) := (domain seed rs).filterMap id

theorem active_codec (seed : List RDF.Quad) (rs : List Rule)
    (fits : (active seed rs).length < RDF.Image.defaultId) :
    let v := Vocabulary.mk (active seed rs) fits
    Codec (domain seed rs) v.tags v.code := by
  apply codec
  intro t h
  exact List.mem_filterMap.mpr ⟨some t, h, rfl⟩

/-- Independently stored logical Pack coordinates agree column for column
with the input of saturation, including a physical default graph. -/
theorem image_coordinates (v : Vocabulary) (docs : List String) (f : RDF.Image.Fact) :
    let row := RDF.Image.store ⟨v.terms, docs⟩ f
    (encode v.code f.quad).val.map UScalar.val = [row.graph, row.s, row.p, row.o] := by
  cases h : (RDF.flatten f.quad).graph <;>
    simp [encode, RDF.Image.store, h, code, number_val]; rfl

end Vocabulary
end RdfRefinement
