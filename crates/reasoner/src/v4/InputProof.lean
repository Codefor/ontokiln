import crates.reasoner.src.v4.RequestOverlayProof
import crates.reasoner.src.v4.OverlayProof

/-! Q2. Start with the RDF triples supplied to the Dataset. Feed their three
terms to the captured overlay builder. Interpret a set iterator by membership
and uniqueness of encoded rows, without prescribing its enumeration order. -/
open Aeneas Aeneas.Std ontokiln_reasoner.v4
open scoped Aeneas
open RDF.Algebra RDF.Image
namespace DatasetRoute.Input
open Extra

variable {D E S : Type} {tab : Tables} {dict : D} {api : overlay.Terms D RDF.Term E}
  {ops : overlay.Rows S RDF.Term} {member : S → CodedRow → Prop}

def lookup (tab : Tables) (t : RDF.Term) := (Indexed.key tab (.fixed t)).join

theorem encoded (tab : Tables) (t : RDF.Term) :
    Overlay.encode (lookup tab) t = code tab t := by
  simp only [lookup, Indexed.key, Indexed.encode, Overlay.encode, Extra.code]
  split_ifs <;> rfl

/-- A witness for the lookup contract, including terms outside the dictionary. -/
def terms : overlay.Terms Tables RDF.Term Unit where
  lookup d t := .ok (lookup d t)
  copy t := .ok t
  read d i := .ok (match d.terms[i.val]? with
    | some t => .Ok t
    | none => .Err ())

theorem term_law (tab : Tables) : Overlay.TermLaw (api := terms) tab (lookup tab) := by
  refine ⟨fun _ => by simp [terms], fun _ => by simp [terms], ?_⟩
  intro t k hk
  have seen := recover tab t
  rw [← encoded, Overlay.encode, hk] at seen
  simp [terms, show tab.terms[k.val]? = some t from seen]

theorem set_law : Overlay.SetLaw (rows := rows) (fun s x => x ∈ s) := by
  refine ⟨by simp [rows], ?_, by simp [rows]⟩
  intro s x
  simp [rows, or_comm]

def raw (t : RDF.Triple) : Overlay.Triple RDF.Term :=
  .make _ [.resource t.subject, .resource (.iri t.predicate), t.object]

def source (extra : List RDF.Triple) (fits : extra.length ≤ Usize.max) :=
  Slice.from (extra.map raw) (by simpa using fits)

theorem build (tl : Overlay.TermLaw (api := api) dict (lookup tab))
    (sl : Overlay.SetLaw (rows := ops) member)
    (extra : List RDF.Triple) (fits : extra.length ≤ Usize.max) :
    overlay.build api ops dict (source extra fits) ⦃ bag =>
      ∀ x, member bag x ↔ x ∈ extra.map (triple tab) ⦄ := by
  have cols : Overlay.mapRow (Overlay.encode (lookup tab)) ∘ raw = triple tab := by
    funext t
    simp [Function.comp, Overlay.mapRow, raw, Overlay.col, encoded, triple]
  simpa only [source, Slice.from_val, List.map_map, cols] using
    Overlay.build_correct tl sl (source extra fits)

def Visits (member : S → CodedRow → Prop) (bag : S) (items : List CodedRow) :=
  items.Nodup ∧ ∀ x, x ∈ items ↔ member bag x

private theorem one_to_one (tab : Tables) : Function.Injective (triple tab) := by
  intro x y eq
  simpa [read_triple] using congrArg (readRow tab) eq

private theorem preimage {items : List CodedRow} {extra : List RDF.Triple}
    (h : items ⊆ extra.map (triple tab)) : ∃ order : List RDF.Triple, items = order.map (triple tab) := by
  induction items with
  | nil => exact ⟨[], rfl⟩
  | cons x xs ih =>
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp (h (by simp : x ∈ x :: xs))
    obtain ⟨ts, rfl⟩ := ih (fun _ hx => h (List.mem_cons_of_mem _ hx))
    exact ⟨t :: ts, rfl⟩

theorem enumeration {extra : List RDF.Triple} {bag : S} {items : List CodedRow}
    (built : ∀ x, member bag x ↔ x ∈ extra.map (triple tab))
    (visit : Visits member bag items) :
    ∃ order, Enumeration extra order ∧ items = order.map (triple tab) := by
  have mem (x : CodedRow) := (visit.2 x).trans (built x)
  obtain ⟨order,rfl⟩ := preimage (fun _ h => (mem _).mp h : items ⊆ extra.map (triple tab))
  refine ⟨order, ?_, rfl⟩
  have same (t : RDF.Triple) : t ∈ order ↔ t ∈ extra := by
    simpa only [List.mem_map_of_injective (one_to_one tab)] using mem (triple tab t)
  exact ⟨(List.nodup_map_iff (one_to_one tab)).mp visit.1,
    fun {_} h => (same _).mpr h, fun {_} h => (same _).mp h⟩

theorem visit_witness {extra : List RDF.Triple} {bag : S}
    (built : ∀ x, member bag x ↔ x ∈ extra.map (triple tab)) :
    Visits member bag ((RDF.distinct extra).map (triple tab)) := by
  refine ⟨(RDF.distinct_nodup _).map (one_to_one _), ?_⟩
  intro x
  simp [built, List.mem_map]

end DatasetRoute.Input
