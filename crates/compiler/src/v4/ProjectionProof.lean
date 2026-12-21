import DecisionRust
import src.engine.ReadContract
import src.engine.ContractDecisions

namespace CoreV4.AP03

theorem selection (obj typ : Bool) :
    Captured.selected obj typ = ContractDecisions.selected obj typ := by
  cases obj <;> cases typ <;> decide

theorem budgets (m d r cap : Nat) :
    (Captured.projectLimit0 m d r cap && Captured.projectLimit1 m d r cap &&
     Captured.projectLimit2 m d r cap && Captured.projectLimit3 m d r cap &&
     Captured.projectLimit4 m d r cap && Captured.projectLimit5 m d r cap) = true ↔
      m ≤ cap ∧ d ≤ cap ∧ r ≤ cap := by
  simp [Captured.projectLimit0, Captured.projectLimit1, Captured.projectLimit2,
    Captured.projectLimit3, Captured.projectLimit4, Captured.projectLimit5]
  grind

theorem counter03 : Captured.selected true false = false := by decide

open RDF

/-- Each hash set is extensional. Object and class tests see decoded, scoped
terms. Graphs disappear only after the metadata test. -/
def rows (docs : List Occurrence) (pred : String) (objects : Option (List Term))
    (classes : Option (List Term)) :=
  distinct ((docs.filter fun row =>
    row.2.triple.predicate == pred &&
    Captured.selected (objects.all (·.contains row.2.triple.object))
      (classes.all fun cs => cs.any fun c => docs.any fun t =>
        t.2.triple == ⟨row.2.triple.subject,
          "http://www.w3.org/1999/02/22-rdf-syntax-ns#type", c⟩)).map
    fun r => (r.1,r.2.triple))

theorem metadata (docs : List Occurrence) (p : String) (os cs : Option (List Term))
    (d : String) (t : Triple) :
    (d,t) ∈ rows docs p os cs ↔ (∃ q, (d,q) ∈ docs ∧ q.triple = t) ∧ t.predicate = p ∧
      (∀ allowed, os = some allowed → t.object ∈ allowed) ∧
      (∀ types, cs = some types → ∃ c ∈ types, ∃ r ∈ docs, r.2.triple =
        ⟨t.subject, "http://www.w3.org/1999/02/22-rdf-syntax-ns#type", c⟩) := by
  cases os <;> cases cs <;>
    simp [rows, Captured.selected, List.any_eq_true] <;> grind

theorem type_projection (docs : List Occurrence) (p : String) (c : Term) (d : String) (t : Triple) :
    (d,t) ∈ rows docs p none (some [c]) ↔
      ∃ q, (d,q) ∈ Product.typedMetadata docs p c ∧ q.triple = t := by
  simp [metadata, Product.type_selection]
  grind

theorem one_per_document (docs : List Occurrence) (p : String) (os cs : Option (List Term)) :
    (rows docs p os cs).Nodup := distinct_nodup _

/-- First by the local scan, then first by ordered document enumeration.
The relation map is indexed by one subject/predicate pair, so hash-map
iteration order across distinct pairs never affects the selected object. -/
def direct {α : Type} (sel member : Bool) (docs : List (List α)) :=
  if Captured.skipPair sel member then none else
  if Captured.fallback sel then (docs.filterMap List.head?).head? else none

theorem first_relation {α : Type} (sel member : Bool) (docs : List (List α)) :
    direct sel member docs = if !sel && member then docs.flatten.head? else none := by
  have eq : (docs.filterMap List.head?).head? = docs.flatten.head? := by
    induction docs with
    | nil => rfl
    | cons xs rest ih => cases xs with
      | nil => exact ih
      | cons => rfl
  cases sel <;> cases member <;> simp [direct, eq, Captured.skipPair, Captured.fallback]

theorem selected_relations (sel member : Bool) :
    (!Captured.skipPair sel member && sel) = sel := by
  cases sel <;> cases member <;> rfl

theorem no_partial {α : Type} (terms : List (Option α)) (n : Nat) (checks : List Bool) :
    (if Captured.positive n && checks.all id && Captured.termCount terms.length then
        terms.mapM id else none).isSome = true ↔
      0 < n ∧ (∀ b ∈ checks, b = true) ∧ terms.length < 4294967295 ∧ none ∉ terms := by
  have success : (terms.mapM id).isSome = true ↔ none ∉ terms := by
    induction terms with
    | nil => simp
    | cons t ts ih => cases t <;> cases h : ts.mapM id <;> simp_all [List.mapM_cons]
  simp only [Captured.positive, Captured.termCount, Bool.and_eq_true, List.all_eq_true,
    id_eq, decide_eq_true_eq]
  split <;> simp_all <;> grind

theorem counter03pair : Captured.skipPair true false = false := by decide

theorem pair_spec (chosen member : Bool) :
    (!Captured.skipPair chosen member) = ContractDecisions.visitPair chosen member := by
  cases chosen <;> cases member <;> rfl

end CoreV4.AP03
