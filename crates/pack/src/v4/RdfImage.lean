import crates.pack.src.v4.Rdf

/-! Logical Pack image at the boundary between RDF and the v4 fields.
Word bounds, byte framing and index integrity are separate obligations. -/
namespace RDF.Image

structure Fact where
  quad : Quad
  asserted : Bool
  origins : List String
  deriving DecidableEq

structure Tables where
  terms : List Term
  documents : List String

structure Encoded where
  graph : Nat
  s : Nat
  p : Nat
  o : Nat
  asserted : Bool
  sources : List Nat
  deriving DecidableEq

def defaultId : Nat := 4294967295

def snapshot (input : List Occurrence) (closed : List Quad) : List Fact :=
  let seed := input.map Prod.snd
  (quads seed closed .closure).map fun q => ⟨q, decide (q ∈ seed), sources input q⟩

def terms (q : Quad) : List Term :=
  let a := flatten q
  a.graph.toList ++ [a.subject, a.predicate, a.object]

def Covers (tables : Tables) (rows : List Fact) : Prop :=
  tables.terms.length < defaultId ∧ ∀ row ∈ rows,
    (∀ t ∈ terms row.quad, t ∈ tables.terms) ∧
    (∀ doc ∈ row.origins, doc ∈ tables.documents)

/-- One witness for the dictionary premise. Any ordering that keeps all
used terms and document IDs is allowed at this level. -/
def tablesFor (rows : List Fact) : Tables :=
  ⟨distinct (rows.flatMap fun f => terms f.quad), distinct (rows.flatMap Fact.origins)⟩

theorem tables_cover (rows : List Fact) (fits : (tablesFor rows).terms.length < defaultId) :
    Covers (tablesFor rows) rows := by
  refine ⟨fits, fun row hr => ⟨fun t ht => ?_, fun d hd => ?_⟩⟩
  · exact (mem_distinct _ _).mpr (List.mem_flatMap.mpr ⟨row,hr,ht⟩)
  · exact (mem_distinct _ _).mpr (List.mem_flatMap.mpr ⟨row,hr,hd⟩)

def store (tables : Tables) (f : Fact) : Encoded :=
  let a := flatten f.quad
  let id := fun t => tables.terms.idxOf t
  ⟨(a.graph.map id).getD defaultId, id a.subject, id a.predicate, id a.object,
   f.asserted, f.origins.map tables.documents.idxOf⟩

private def graphAt (tables : Tables) (i : Nat) : Option (Option Term) :=
  if i = defaultId then some none else tables.terms[i]?.map some

def read (tables : Tables) (r : Encoded) : Option Fact := do
  let g ← graphAt tables r.graph
  let q ← check ⟨g, ← tables.terms[r.s]?, ← tables.terms[r.p]?, ← tables.terms[r.o]?⟩
  return ⟨q, r.asserted, ← r.sources.mapM (fun i => tables.documents[i]?)⟩

private theorem back {α : Type} [DecidableEq α] (xs : List α) (x : α) (h : x ∈ xs) :
    xs[xs.idxOf x]? = some x := by
  have hi := List.idxOf_lt_length_iff.mpr h
  rw [List.getElem?_eq_getElem hi, List.getElem_idxOf]

private theorem mapped {α β : Type} (f : α → β) (g : β → Option α)
    (xs : List α) (law : ∀ x ∈ xs, g (f x) = some x) :
    (xs.map f).mapM g = some xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [law a (by simp), ih (fun x hx => law x (by simp [hx]))]

theorem roundtrip (tables : Tables) (rows : List Fact) (cover : Covers tables rows) :
    (rows.map (store tables)).mapM (read tables) = some rows := by
  apply mapped
  intro f hf
  obtain ⟨hs, hd⟩ := cover.2 f hf
  have docs := mapped tables.documents.idxOf (fun i => tables.documents[i]?) f.origins
    (fun x h => back _ _ (hd x h))
  let a := flatten f.quad
  have term := fun t (h : t ∈ terms f.quad) => back _ _ (hs t h)
  have graph :
      (if (store tables f).graph = defaultId then some none else
        tables.terms[(store tables f).graph]?.map some) = some a.graph := by
    cases h : (flatten f.quad).graph with
    | none => simp [store, h]
    | some g =>
      have mem : g ∈ terms f.quad := by simp [terms, h]
      have lt := Nat.lt_trans (List.idxOf_lt_length_iff.mpr (hs g mem)) cover.1
      simp [store, h, Nat.ne_of_lt lt, term g mem]
  have valid := (check_exact a f.quad).mpr rfl
  unfold read
  unfold graphAt
  rw [graph]
  simp [store, term _ (by simp [terms] : (flatten f.quad).subject ∈ terms f.quad),
    term _ (by simp [terms] : (flatten f.quad).predicate ∈ terms f.quad),
    term _ (by simp [terms] : (flatten f.quad).object ∈ terms f.quad), docs, valid, a]

theorem snapshot_exact (input : List Occurrence) (closed : List Quad) (f : Fact) :
    f ∈ snapshot input closed ↔
      (f.quad ∈ input.map Prod.snd ∨ f.quad ∈ closed) ∧
      f.asserted = decide (f.quad ∈ input.map Prod.snd) ∧ f.origins = sources input f.quad := by
  cases f
  simp [snapshot, quads]
  grind

theorem observations {α : Type} (tables : Tables) (rows : List Fact) (cover : Covers tables rows)
    (observe : List Fact → α) :
    ((rows.map (store tables)).mapM (read tables)).map observe = some (observe rows) := by
  rw [roundtrip tables rows cover]
  rfl

end RDF.Image
