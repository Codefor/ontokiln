import crates.compiler.src.v4_materialize.ConstantProof
import crates.compiler.src.v4_materialize.RdfExpansionProof

/-! Relate normalized rule tokens to the independent domain. The two
branches supply the same coverage, tags and encoded seed to rdf_build. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RDF.Datalog RdfRefinement RdfRefinement.Plan
namespace RuleConstants.Source

def atoms (spell : Spell) (rs : List Rule) :=
  (rs.flatMap fun r => r.head :: r.body).map (tokens spell)

private theorem named (spell : Spell) (rs : List Rule) (s : String) :
    some s ∈ ((atoms spell rs).map words).flatten ↔
      ∃ t, some t ∈ domain [] rs ∧ spell t = s := by
  let cs := rs.flatMap fun r => (r.head :: r.body).flatMap cells
  have project : ((atoms spell rs).map words).flatten =
      cs.map (fun x => word (token spell x)) := by
    have one (a : RDF.Datalog.Atom) :
        words (tokens spell a) = (cells a).map (fun x => word (token spell x)) := rfl
    rw [atoms, List.map_map, ← List.flatMap_def, List.flatMap_assoc]
    simp only [Function.comp_def, one, cs, List.map_flatMap]
  rw [project, List.mem_map]
  have member (t : RDF.Term) : some t ∈ domain [] rs ↔ Cell.fixed (some t) ∈ cs := by
    simp only [domain, RDF.mem_distinct, List.cons_append, List.flatMap_nil, List.nil_append,
      List.mem_cons, reduceCtorEq, false_or, List.mem_filterMap]
    constructor
    · rintro ⟨c, h, e⟩
      cases c with
      | var => contradiction
      | fixed x =>
        have eq : x = some t := Option.some.inj e
        subst x
        exact h
    · exact fun h => ⟨_, h, rfl⟩
  constructor
  · rintro ⟨c,h,e⟩
    match c with
    | .fixed (some t) => exact ⟨t, (member t).mpr h, Option.some.inj e⟩
    | .fixed none | .var _ => contradiction
  · rintro ⟨t,h,rfl⟩
    exact ⟨_, (member t).mp h, rfl⟩

def Missing (old : Vocabulary) (spell : Spell) (rs : List Rule) (extra : List String) : Prop :=
  extra.Pairwise (· < ·) ∧ ∀ s, s ∈ extra ↔
    s ∉ old.terms.map spell ∧ ∃ t, some t ∈ domain [] rs ∧ spell t = s

theorem missing_exact {I D : Type} {stream : constants.Rows I String}
    {dict : constants.Dictionary D String} {rows : I → List Atom} {extra : D → List String}
    (old : Vocabulary) (spell : Spell) (rs : List Rule) (cp : core.marker.Copy String)
    (ops : Operations dict (old.terms.map spell) extra) (iter : Stream stream rows)
    (i : I) (d : D) (empty : extra d = []) (input : rows i = atoms spell rs) :
    constants.collect cp stream dict i d ⦃ out => Missing old spell rs (extra out) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (collect_exact cp ops iter i d empty)
  rintro out ⟨order, exactKeys⟩
  refine ⟨order, fun s => ?_⟩
  rw [exactKeys, needed, input, named]

variable {old : Vocabulary} {spell : Spell} {rs : List Rule} {seed : List RDF.Quad}
    {extra : List String} {parse : String → RDF.Term}

def Seeded (old : Vocabulary) (seed : List RDF.Quad) : Prop :=
  ∀ q ∈ seed, ∀ t ∈ RDF.Image.terms q, t ∈ old.terms

def Canonical (old : Vocabulary) (spell : Spell) (parse : String → RDF.Term) (rs : List Rule) : Prop :=
  ∀ t, t ∈ old.terms ∨ some t ∈ domain [] rs → parse (spell t) = t

private theorem covered (h : Missing old spell rs extra) (base : Seeded old seed)
    (back : Canonical old spell parse rs) (v : Vocabulary) (sub : old.terms ⊆ v.terms)
    (fresh : ∀ s ∈ extra, parse s ∈ v.terms) :
    ∀ t, some t ∈ domain seed rs → t ∈ v.terms := by
  intro t ht
  have known : t ∈ old.terms ∨ some t ∈ domain [] rs := by
    simp only [domain, RDF.mem_distinct, List.mem_cons, List.mem_append, List.flatMap_nil,
      List.not_mem_nil, reduceCtorEq, false_or] at ht ⊢
    rcases ht with seen | c
    · obtain ⟨q,hq,mem⟩ := List.mem_flatMap.mp seen
      left
      apply base q hq
      cases hg : (RDF.flatten q).graph <;> simp [RDF.Image.terms, hg] at mem ⊢ <;> grind
    · exact .inr c
  rw [← back t known]
  by_cases already : spell t ∈ old.terms.map spell
  · obtain ⟨x,hx,eq⟩ := List.mem_map.mp already
    rw [← eq, back x (.inl hx)]
    exact sub hx
  · exact fresh _ ((h.2 _).mpr ⟨already,t,known.resolve_left (fun ht =>
      already (List.mem_map_of_mem ht)),rfl⟩)

theorem unchanged (h : Missing old spell rs []) (base : Seeded old seed)
    (back : Canonical old spell parse rs) :
    ∀ t, some t ∈ domain seed rs → t ∈ old.terms :=
  covered h base back old (fun _ ht => ht) (by simp)

theorem expanded {out : Expanded String} (h : Missing old spell rs extra)
    (base : Seeded old seed) (back : Canonical old spell parse rs)
    (fits : old.terms.length + extra.length < RDF.Image.defaultId)
    (done : Expansion.Source.Built (Vocabulary.tag ∘ parse) (old.terms.map spell) extra out) :
    ∃ dst : Vocabulary, dst.terms.Nodup ∧ dst.terms.map spell = out.words.val ∧
      dst.tags.val = out.kinds.val ∧ (∀ t, some t ∈ domain seed rs → t ∈ dst.terms) ∧
      Remap.Corresponds old dst out.mapping.slice ∧
      Remap.rows out.mapping.slice (seed.map (encode old.code)) ⦃ qs =>
        qs = seed.map (encode dst.code) ⦄ := by
  have canon (s) (hs : s ∈ extra) : spell (parse s) = s := by
    obtain ⟨_,t,ht,rfl⟩ := (h.2 s).mp hs
    rw [back t (.inr ht)]
  obtain ⟨v,decoded,unique,words,fresh,_,remap⟩ := Expansion.Source.dictionary_image old spell parse
    (fun t ht => back t (.inl ht)) canon fits done
  refine ⟨v,unique,words,?_,covered h base back v (fun t ht => (remap t ht).1) fresh,
    remap, Remap.encoded_rows remap seed base⟩
  rw [Vocabulary.tags, Slice.from_val, decoded, List.map_map, done.1]

end RuleConstants.Source
