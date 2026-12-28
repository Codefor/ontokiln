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

end PublicOutput
