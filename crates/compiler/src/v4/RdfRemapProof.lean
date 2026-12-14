import crates.compiler.src.v4.TermRemapProof
import crates.compiler.src.v4_materialize.RdfPlanProof

/-! A document-local dictionary and the rule-extended dictionary use the
same Rust remapper. The driver sequences calls in input order. Iterator
and slice adapters remain external to the capture. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4
open scoped Aeneas
open RDF.Image
namespace RdfRefinement.Remap

def Corresponds (src dst : Vocabulary) (mapping : Slice U32) : Prop :=
  ∀ t ∈ src.terms, t ∈ dst.terms ∧ mapping.val[(src.number t).val]? = some (dst.number t)

def dictionary (src dst : Vocabulary) : Slice U32 :=
  Slice.from (src.terms.map dst.number) (by
    rw [List.length_map]
    have limit : src.terms.length < 4294967295 := src.fits
    scalar_tac)

theorem extension (src dst : Vocabulary) (extendsTerms : src.terms ⊆ dst.terms) :
    Corresponds src dst (dictionary src dst) := by
  intro t ht
  refine ⟨extendsTerms ht, ?_⟩
  rw [dictionary, Slice.from_val, List.getElem?_map, Vocabulary.number_val,
    List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr ht), List.getElem_idxOf]
  rfl

variable {src dst : Vocabulary} {mapping : Slice U32}

private theorem cell (h : Corresponds src dst mapping) (t : Option RDF.Term)
    (inside : ∀ x, t = some x → x ∈ src.terms) :
    term_remap.mapped (src.code t) mapping RuleHead.defaultGraph ⦃ id => id = dst.code t ⦄ := by
  cases t with
  | none => simp [term_remap.mapped, Vocabulary.code]
  | some x =>
    have mem := inside x rfl
    have ne : src.number x ≠ RuleHead.defaultGraph := by
      have lt := Nat.lt_trans (List.idxOf_lt_length_iff.mpr mem) src.fits
      intro eq
      rw [← Vocabulary.number_val, eq] at lt
      exact absurd lt (by decide)
    simp only [Vocabulary.code]
    unfold term_remap.mapped
    split
    · contradiction
    apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .Usize (src.number x) (by scalar_tac))
    intro i eq
    have read := (h x mem).2
    rw [← eq] at read
    obtain ⟨hi, val⟩ := List.getElem?_eq_some_iff.mp read
    apply Aeneas.Std.WP.spec_mono (Slice.index_usize_spec mapping i hi)
    intro y hy
    exact hy.trans val

theorem encoded_quad (h : Corresponds src dst mapping) (q : RDF.Quad)
    (inside : ∀ t ∈ terms q, t ∈ src.terms) :
    term_remap.remap_quad (encode src.code q) mapping RuleHead.defaultGraph
      ⦃ r => r = encode dst.code q ⦄ := by
  have g := cell h (RDF.flatten q).graph
    (fun x he => inside x (by simp [terms, he]))
  have fixed (t : RDF.Term) (mem : t ∈ terms q) :=
    cell h (some t) (by intro x eq; exact Option.some.inj eq ▸ inside _ mem)
  have s := fixed (RDF.flatten q).subject (by simp [terms])
  have p := fixed (RDF.flatten q).predicate (by simp [terms])
  have o := fixed (RDF.flatten q).object (by simp [terms])
  unfold term_remap.remap_quad
  have read (i : Usize) (t : Option RDF.Term)
      (atWord : (encode src.code q).val[i.val]? = some (src.code t)) :
      Aeneas.Std.Array.index_usize (encode src.code q) i = .ok (src.code t) := by
    simp [Aeneas.Std.Array.index_usize, atWord]
  simp only [read 0#usize (RDF.flatten q).graph (by simp [encode]),
    read 1#usize (some (RDF.flatten q).subject) (by simp [encode]),
    read 2#usize (some (RDF.flatten q).predicate) (by simp [encode]),
    read 3#usize (some (RDF.flatten q).object) (by simp [encode]), Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind g
  rintro _ rfl
  apply Aeneas.Std.WP.spec_bind s
  rintro _ rfl
  apply Aeneas.Std.WP.spec_bind p
  rintro _ rfl
  apply Aeneas.Std.WP.spec_bind o
  rintro _ rfl
  exact (Aeneas.Std.WP.spec_ok _).mpr rfl

def rows (mapping : Slice U32) :=
  Plan.each (fun q => term_remap.remap_quad q mapping RuleHead.defaultGraph)

theorem encoded_rows (h : Corresponds src dst mapping) (qs : List RDF.Quad)
    (inside : ∀ q ∈ qs, ∀ t ∈ terms q, t ∈ src.terms) :
    rows mapping (qs.map (encode src.code)) ⦃ rs => rs = qs.map (encode dst.code) ⦄ := by
  induction qs with
  | nil => simp [rows, Plan.each]
  | cons q qs ih =>
    simp only [rows, List.map_cons, Plan.each]
    apply Aeneas.Std.WP.spec_bind (encoded_quad h q (inside q (by simp)))
    rintro _ rfl
    apply Aeneas.Std.WP.spec_bind (ih (fun x hx => inside x (by simp [hx])))
    rintro _ rfl
    exact (Aeneas.Std.WP.spec_ok _).mpr rfl

end RdfRefinement.Remap
