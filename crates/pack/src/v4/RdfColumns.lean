import crates.pack.src.v4.RdfImage
import crates.pack.src.v4.compile_rows

/-! Common interface for two independently extracted programs. The producer
chooses one physical order for all columns. Each interval belongs to that
same fact, including empty intervals and the last row. -/
namespace RDF.Image

def coordinates (tab : Tables) (f : Fact) : List Nat :=
  let r := store tab f
  [r.graph, r.s, r.p, r.o]

def Origins {D : Type} (val : D → Nat) (tab : Tables) (facts : List Fact)
    (offsets : List Nat) (ids : List D) : Prop :=
  ∀ i f, facts[i]? = some f → ∃ ds,
    CompileRows.rangeAt offsets ids i = some ds ∧
    (ds.map val).Perm (store tab f).sources

def Aligned {D : Type} (val : D → Nat) (tab : Tables) (input : List Occurrence)
    (closed : List Quad) (c : CompileRows.Columns (List D) D) : Prop :=
  Covers tab (snapshot input closed) ∧
  ∃ facts, facts.Perm (snapshot input closed) ∧
    c.quads.Nodup ∧ c.quads.map (List.map val) = facts.map (coordinates tab) ∧
    c.flags = facts.map Fact.asserted ∧
    Origins val tab facts c.offsets c.ids

/-- Only field copies cross the boundary between the two captures. -/
def Attached {D B : Type} (c : CompileRows.Columns (List D) D) (bytes : List B)
    (quads : List (List D)) (bitmap : List B) (offsets : List Nat) (ids : List D) : Prop :=
  quads = c.quads ∧ bitmap = bytes ∧ offsets = c.offsets ∧ ids = c.ids

end RDF.Image
