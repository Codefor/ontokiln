import src.engine.isolation

open Isolation

private def step : Action Nat Nat Unit Nat := fun _ t acc =>
  if t = 0 then (.error 9, ()) else (.ok [t + acc.length], ())

theorem ordered_chain : chain step () [] [4,7] = .ok [4,8] ∧
    chain step () [] [4,0,7] = .error 9 ∧ chain step () [] [7] = .ok [7] := by
  exact ⟨rfl,rfl,rfl⟩

private def before : Nat → Option Nat := fun _ => none

-- Slot 2 replaces slot 1 after the same configuration and shape return.
theorem stale_completion :
    completeSlot (E := Nat) (completeSlot (E := Nat) before 2 (.ok 23)) 1 (.ok 17) 2 = some 23 ∧
    completeSlot (E := Nat) (completeSlot (E := Nat) before 2 (.ok 23)) 1 (.ok 17) 1 = some 17 := by
  decide

theorem failed_slot :
    completeSlot (E := Nat) (completeSlot before 2 (.error 9)) 2 (.ok 23) 2 = some 23 ∧
    completeSlot before 2 (.error 9) 2 = none ∧
    completeSlot (completeSlot (E := Nat) before 1 (.ok 17)) 2 (.error 9) 1 = some 17 := by decide
