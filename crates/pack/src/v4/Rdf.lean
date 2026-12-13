import Std

/-!
RDF 1.2 Concepts §§3–4, at the boundary *after* syntax and IRI resolution.
Inputs are well-formed, including BCP 47 tags and datatype IRIs. Use 'tagged'
for rdf:langString / rdf:dirLangString. Blank identities are local to one
parsed document, shared across all its graphs. There are no Pack IDs here.
-/
namespace RDF

inductive Resource where
  | iri (value : String)
  | blank (document localName : String)
  deriving DecidableEq

inductive Direction where
  | ltr | rtl
  deriving DecidableEq

inductive Literal where
  | typed (lexical datatype : String)
  | language (lexical tag : String) (direction : Option Direction)
  deriving DecidableEq

def plain (s : String) := Literal.typed s "http://www.w3.org/2001/XMLSchema#string"

def tagged (s tag : String) (direction : Option Direction := none) :=
  Literal.language s tag.toLower direction

inductive Term where
  | resource (value : Resource)
  | literal (value : Literal)
  | triple (subject : Resource) (predicate : String) (object : Term)
  deriving DecidableEq

structure Triple where
  subject : Resource
  predicate : String
  object : Term
  deriving DecidableEq

structure Quad where
  graph : Option Resource
  triple : Triple
  deriving DecidableEq

/-- Position check on already parsed terms, prior to constructing a fact. -/
structure Raw where
  graph : Option Term
  subject : Term
  predicate : Term
  object : Term
  deriving DecidableEq

def flatten (q : Quad) : Raw :=
  ⟨q.graph.map Term.resource, .resource q.triple.subject,
    .resource (.iri q.triple.predicate), q.triple.object⟩

def check : Raw → Option Quad
  | ⟨none, .resource s, .resource (.iri p), o⟩ => some ⟨none, ⟨s, p, o⟩⟩
  | ⟨some (.resource g), .resource s, .resource (.iri p), o⟩ => some ⟨some g, ⟨s, p, o⟩⟩
  | _ => none

/-- A relation may be infinite. Empty named graphs have no representation in
this fragment. A document identifier is not a graph name. -/
abbrev Relation := Quad → Prop

structure Dataset where
  asserted : Relation
  consequences : Relation

inductive View where
  | asserted | inferred | closure
  deriving DecidableEq

/-- OntoKiln's three views. Subtraction takes place on whole quads. -/
def visible (d : Dataset) (v : View) (q : Quad) : Prop :=
  match v with
  | .asserted => d.asserted q
  | .inferred => d.consequences q ∧ ¬d.asserted q
  | .closure => d.asserted q ∨ d.consequences q

/-- SPARQL default graph policy of this engine. A three-term rule instead
uses the physical quad ⟨none, t⟩. -/
def defaultGraph (d : Dataset) (v : View) (t : Triple) : Prop :=
  ∃ graph, visible d v ⟨graph, t⟩

/-- Executable finite representatives. Order is unobservable. -/
def distinct {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

def dataset (seed results : List Quad) : Dataset := ⟨(· ∈ seed), (· ∈ results)⟩

def quads (seed results : List Quad) (v : View) : List Quad :=
  distinct <| match v with
    | .asserted => seed
    | .inferred => results.filter (fun q => decide (q ∉ seed))
    | .closure => seed ++ results

def unionGraph (seed results : List Quad) (v : View) : List Triple :=
  distinct ((quads seed results v).map Quad.triple)

abbrev Occurrence := String × Quad

def sources (input : List Occurrence) (q : Quad) : List String :=
  distinct ((input.filter (fun e => decide (e.2 = q))).map Prod.fst)

theorem check_exact (raw : Raw) (q : Quad) : check raw = some q ↔ raw = flatten q := by
  constructor
  · unfold check
    split <;> simp <;> rintro rfl <;> simp [flatten]
  · rintro rfl
    rcases q with ⟨_ | g, ⟨s, p, o⟩⟩ <;> rfl

theorem language_identity (s t l m : String) (a b : Option Direction) :
    tagged s l a = tagged t m b ↔ s = t ∧ l.toLower = m.toLower ∧ a = b := by
  simp [tagged]

theorem views_partition (d : Dataset) (q : Quad) :
    (visible d .closure q ↔ visible d .asserted q ∨ visible d .inferred q) ∧
      ¬(visible d .asserted q ∧ visible d .inferred q) := by
  simp only [visible]
  exact ⟨⟨fun h => by
    by_cases ha : d.asserted q
    · exact .inl ha
    · exact .inr ⟨h.resolve_left ha, ha⟩, fun h => h.imp_right And.left⟩,
    fun h => h.2.2 h.1⟩

theorem closure_union (d : Dataset) (t : Triple) :
    defaultGraph d .closure t ↔ defaultGraph d .asserted t ∨ defaultGraph d .inferred t := by
  simp only [defaultGraph, (views_partition _ _).1, exists_or]

variable {α : Type} [DecidableEq α]

@[simp] theorem mem_distinct (x : α) (xs : List α) : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons a xs ih =>
    rw [distinct]
    split
    · rename_i h
      rw [ih, List.mem_cons]
      exact ⟨Or.inr, fun e => e.elim (fun eq => eq.symm ▸ h) id⟩
    · simp [ih]

theorem distinct_nodup (xs : List α) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons a xs ih =>
    rw [distinct]
    split
    · exact ih
    · simp_all

theorem quads_exact (seed results : List Quad) (v : View) :
    (quads seed results v).Nodup ∧
      ∀ q, q ∈ quads seed results v ↔ visible (dataset seed results) v q := by
  refine ⟨distinct_nodup _, ?_⟩
  cases v <;> simp [quads, visible, dataset]

theorem union_exact (seed results : List Quad) (v : View) :
    (unionGraph seed results v).Nodup ∧
      ∀ t, t ∈ unionGraph seed results v ↔ defaultGraph (dataset seed results) v t := by
  refine ⟨distinct_nodup _, fun t => ?_⟩
  rw [unionGraph, mem_distinct, List.mem_map]
  constructor
  · rintro ⟨⟨g, t⟩, h, rfl⟩
    exact ⟨g, (quads_exact _ _ _).2 _ |>.mp h⟩
  · rintro ⟨g, h⟩
    exact ⟨⟨g, t⟩, ((quads_exact _ _ _).2 _).mpr h, rfl⟩

theorem sources_exact (input : List Occurrence) (q : Quad) :
    (sources input q).Nodup ∧ ∀ doc, doc ∈ sources input q ↔ (doc, q) ∈ input := by
  refine ⟨distinct_nodup _, ?_⟩
  simp [sources]

end RDF
