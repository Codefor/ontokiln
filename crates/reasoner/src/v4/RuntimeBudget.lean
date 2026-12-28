namespace RuntimeBudget

def reserve (limit live bytes : Nat) : Option Nat :=
  if live + bytes ≤ limit then some (live + bytes) else none

def appendBytes (hasPrevious : Bool) (separator value : Nat) : Nat :=
  (if hasPrevious then separator else 0) + value

/-- A native component needs a visit even with an empty value set. -/
def nativeWork (valuesPerFocus : List Nat) : Nat :=
  max 1 ((valuesPerFocus.map (max 1)).sum)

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

end RuntimeBudget
