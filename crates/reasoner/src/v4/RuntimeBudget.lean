namespace RuntimeBudget

def reserve (limit live bytes : Nat) : Option Nat :=
  if live + bytes ≤ limit then some (live + bytes) else none

def appendBytes (hasPrevious : Bool) (separator value : Nat) : Nat :=
  (if hasPrevious then separator else 0) + value

/-- A native component needs a visit even with an empty value set. -/
def nativeWork (valuesPerFocus : List Nat) : Nat :=
  max 1 ((valuesPerFocus.map (max 1)).sum)

inductive ClassProjection where
  | fallback
  | stopped
  | scan (room charged : Nat)
  deriving DecidableEq

/-- The local cap selects the graph route. Only accepted ranges request
a charge for their entire physical width before reading any candidate. -/
def classProjection (room used limit width : Nat) : ClassProjection :=
  if width ≤ room then
    match reserve limit used width with
    | some next => .scan (room - width) next
    | none => .stopped
  else .fallback

theorem reserve_exact (limit live bytes next : Nat) :
    reserve limit live bytes = some next ↔ live + bytes ≤ limit ∧ next = live + bytes := by
  unfold reserve
  split <;> rename_i bound
  · simp [bound, eq_comm]
  · simp [bound]

theorem release_restores (live bytes : Nat) : live + bytes - bytes = live := by
  omega

theorem append_bound (limit live separator value next : Nat) (previous : Bool)
    (h : reserve limit live (appendBytes previous separator value) = some next) :
    next ≤ limit := by
  have ⟨fits, assigned⟩ := (reserve_exact _ _ _ _).mp h
  simpa [assigned] using fits

theorem class_projection_scan (room used limit width left charged : Nat) :
    classProjection room used limit width = .scan left charged ↔
      width ≤ room ∧ used + width ≤ limit ∧ left = room - width ∧ charged = used + width := by
  by_cases roomOK : width ≤ room <;> by_cases budgetOK : used + width ≤ limit <;>
    simp [classProjection, reserve, roomOK, budgetOK, eq_comm]

theorem class_projection_fallback (room used limit width : Nat) :
    classProjection room used limit width = .fallback ↔ room < width := by
  by_cases roomOK : width ≤ room <;> by_cases budgetOK : used + width ≤ limit <;>
    simp [classProjection, reserve, roomOK, budgetOK] <;> omega

theorem class_projection_stop (room used limit width : Nat) :
    classProjection room used limit width = .stopped ↔
      width ≤ room ∧ limit < used + width := by
  by_cases roomOK : width ≤ room <;> by_cases budgetOK : used + width ≤ limit <;>
    simp [classProjection, reserve, roomOK, budgetOK] <;> omega

end RuntimeBudget

namespace RuntimeBudget

/-- Independent specification of a non-refundable request budget. Each
stage is atomic and only batches which pass their local guards enter here.
Live buffers have a separate return protocol and are not work. -/
def remainingRun (limit used : Nat) (charges : List Nat) : Option Nat :=
  if used + charges.sum ≤ limit then some (used + charges.sum) else none

end RuntimeBudget
