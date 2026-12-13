import src.engine.isolation

open Isolation

private def step : Action Nat Nat Unit Nat := fun _ t acc =>
  if t = 0 then (.error 9, ()) else (.ok [t + acc.length], ())

theorem ordered_chain : chain step () [] [4,7] = .ok [4,8] ∧
    chain step () [] [4,0,7] = .error 9 ∧ chain step () [] [7] = .ok [7] := by
  exact ⟨rfl,rfl,rfl⟩
