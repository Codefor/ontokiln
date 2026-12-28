import Std

/-! The SELECT evaluator supplies ordered rows of bound variables. The
codec supplies the actual byte widths, including the public SPARQL JSON envelope and delimiters. This model does not specify that codec. -/
namespace PublicOutput

def row (keep : Nat → Bool) (bindings : List (Nat × Nat)) : List (Nat × Nat) :=
  bindings.filter (fun binding => keep binding.1)

def rows (keep : Nat → Bool) (bindings : List (List (Nat × Nat))) :=
  bindings.map (row keep)

/-- A SELECT plan masks its declared columns once. The mask keeps slot
positions even when a row has an unbound value. -/
def selectSlots (keep : Nat → Bool) (columns : List Nat) : List (Option Nat) :=
  columns.map fun column => if keep column then some column else none

def slotBindings : List (Option Nat) → List (Option Nat) → List (Nat × Nat)
  | [], _ | _, [] => []
  | some c :: columns, some v :: values => (c, v) :: slotBindings columns values
  | _ :: columns, _ :: values => slotBindings columns values

def deliver (limit header trailer : Nat) (encode : List (Nat × Nat) → Nat)
    (keep : Nat → Bool) (bindings : List (List (Nat × Nat))) : Option Nat :=
  let bytes := header + ((rows keep bindings).map encode).sum + trailer
  if bytes ≤ limit then some bytes else none

/-- Plan membership once, then visit each internal slot once per emitted
row. The counters measure logical probes, independent of the JSON codec. -/
def projectBatch (keep : Nat → Bool) (columns : List Nat)
    (values : List (List (Option Nat))) : Nat × Nat × List (List (Nat × Nat)) :=
  let slots := selectSlots keep columns
  (columns.length, slots.length * values.length, values.map (slotBindings slots))

theorem selected_before_encoding (keep : Nat → Bool) (columns : List Nat)
    (values : List (Option Nat)) :
    slotBindings (selectSlots keep columns) values =
      row keep (slotBindings (columns.map some) values) := by
  induction columns generalizing values with
  | nil => simp [selectSlots, slotBindings, row]
  | cons column columns ih =>
    cases values with
    | nil => simp [selectSlots, slotBindings, row]
    | cons value values =>
      have slots : selectSlots keep (column :: columns) =
          (if keep column then some column else none) :: selectSlots keep columns := rfl
      rw [slots]
      cases value <;> cases h : keep column <;>
        simp [slotBindings, row, h, ih]

theorem binding_exact (keep : Nat → Bool) (bindings : List (Nat × Nat))
    (binding : Nat × Nat) : binding ∈ row keep bindings ↔
    binding ∈ bindings ∧ keep binding.1 = true := by
  simp [row]

theorem preserves_solutions (keep : Nat → Bool) (bindings : List (List (Nat × Nat))) :
    (rows keep bindings).length = bindings.length := by simp [rows]

theorem budget_exact (header trailer : Nat) (encode : List (Nat × Nat) → Nat)
    (keep : Nat → Bool) (bindings : List (List (Nat × Nat))) (limit : Nat) :
    let bytes := header + ((rows keep bindings).map encode).sum + trailer
    deliver limit header trailer encode keep bindings = some bytes ↔ bytes ≤ limit := by
  dsimp
  simp [deliver]

theorem project_batch_exact (keep : Nat → Bool) (columns : List Nat)
    (values : List (List (Option Nat))) :
    projectBatch keep columns values =
      (columns.length, columns.length * values.length,
        rows keep (values.map (slotBindings (columns.map some)))) := by
  simp only [projectBatch, rows, List.map_map]
  have same : slotBindings (selectSlots keep columns) =
      row keep ∘ slotBindings (columns.map some) := by
    funext value
    exact selected_before_encoding keep columns value
  rw [same]
  simp [selectSlots]

end PublicOutput
