import crates.pack.src.v4.Rdf
import crates.pack.src.v4.dataset_union

/-! The refinement points *towards* the reference. Rdf.lean imports no Pack
definitions. Only used coordinates matter, so no injectivity on dummy
dictionary entries or agreement between unrelated Pack files is needed. -/
namespace PackMatching.RdfRows
open DatasetUnion (spo)

structure Dictionary where
  resource : Word → RDF.Resource
  predicate : Word → String
  object : Word → RDF.Term

def decode (d : Dictionary) (t : DatasetUnion.Triple) : RDF.Triple :=
  ⟨d.resource t.s, d.predicate t.p, d.object t.o⟩

def quad (d : Dictionary) (r : Row) : RDF.Quad :=
  ⟨if r.quad.graph = maxWord then none else some (d.resource r.quad.graph), decode d (spo r)⟩

def relation (d : Dictionary) (rows : List Row) (bit : Bool) : RDF.Relation :=
  fun q => ∃ r ∈ rows, r.asserted = bit ∧ quad d r = q

def interpret (d : Dictionary) (rows : List Row) : RDF.Dataset :=
  ⟨relation d rows true, relation d rows false⟩

def view : View → RDF.View
  | .asserted => .asserted
  | .inferred => .inferred
  | .closure => .closure

/-- The external dictionary respects RDF identity for the triples in use.
A decoded physical fact has a single assertion status. Index integrity on
its own does not imply either requirement. -/
structure Faithful (d : Dictionary) (rows : List Row) : Prop where
  reflect : ∀ a ∈ rows, ∀ b ∈ rows, decode d (spo a) = decode d (spo b) → spo a = spo b
  agree : ∀ a ∈ rows, ∀ b ∈ rows, quad d a = quad d b → a.asserted = b.asserted

private theorem visible_iff (d : Dictionary) (rows : List Row) (ok : Faithful d rows)
    (v : View) (q : RDF.Quad) :
    RDF.visible (interpret d rows) (view v) q ↔
      ∃ r ∈ rows, Eligible { view := v } r ∧ quad d r = q := by
  cases v with
  | asserted => simp [view, RDF.visible, interpret, relation, Eligible]
  | inferred =>
    simp only [view, RDF.visible, interpret, relation]
    constructor
    · rintro ⟨⟨r, h, bit, eq⟩, _⟩
      exact ⟨r, h, by simp [Eligible, bit], eq⟩
    · rintro ⟨r, h, e, rfl⟩
      have bit := e.2.2.2.2.2 rfl
      refine ⟨⟨r, h, bit, rfl⟩, ?_⟩
      rintro ⟨s, hs, hb, eq⟩
      have := ok.agree s hs r h eq
      simp [bit, hb] at this
  | closure =>
    simp only [view, RDF.visible, interpret, relation]
    constructor
    · rintro (⟨r, h, _, eq⟩ | ⟨r, h, _, eq⟩) <;> exact ⟨r, h, by simp [Eligible], eq⟩
    · rintro ⟨r, h, _, eq⟩
      cases bit : r.asserted with
      | true => exact .inl ⟨r, h, bit, eq⟩
      | false => exact .inr ⟨r, h, bit, eq⟩

theorem decoded_union (d : Dictionary) (rows : List Row) (ok : Faithful d rows)
    (v : View) (ts : List DatasetUnion.Triple) (unique : ts.Nodup)
    (spec : ∀ t, t ∈ ts ↔ ∃ r ∈ rows, Eligible { view := v } r ∧ spo r = t) :
    (ts.map (decode d)).Nodup ∧ ∀ t, t ∈ ts.map (decode d) ↔
      RDF.defaultGraph (interpret d rows) (view v) t := by
  constructor
  · rw [List.Nodup, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ unique
    intro a b ha hb ne eq
    obtain ⟨x, hx, _, rfl⟩ := (spec a).mp ha
    obtain ⟨y, hy, _, rfl⟩ := (spec b).mp hb
    exact ne (ok.reflect x hx y hy eq)
  · intro t
    simp only [RDF.defaultGraph, visible_iff d rows ok, List.mem_map, spec]
    constructor
    · rintro ⟨_, ⟨r, h, e, rfl⟩, rfl⟩
      exact ⟨(quad d r).graph, r, h, e, rfl⟩
    · rintro ⟨_, r, h, e, eq⟩
      exact ⟨spo r, ⟨r, h, e, rfl⟩, congrArg RDF.Quad.triple eq⟩

end PackMatching.RdfRows
