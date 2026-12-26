import DecisionRust
import src.engine.Cost

/-! K17. Selection given two priced alternatives and their feasibility
bits. This makes no global optimality claim over all join permutations. -/
namespace Cost.Strategy

theorem counterseek : Captured.useKey 2 3 = true := by decide
theorem counterchoice : Captured.preferHash true true 9 8 = true := by decide

def pick (stream hash : Bool) (a b : Nat) : Option Bool :=
  if Captured.preferHash stream hash a b then some true else if stream then some false else none

theorem access (index scan : Nat) : Captured.useKey index scan = preferSeek index scan := rfl

theorem cheapest_access (index scan : Nat) :
    (if Captured.useKey index scan then index else scan) = min index scan := by
  simp [Captured.useKey]
  split <;> omega

theorem equivalent (stream hash : Bool) (a b : Nat) :
    pick stream hash a b = choosePlan stream hash a b := by
  cases stream <;> cases hash <;> by_cases h : b < a <;>
    simp [pick, Captured.preferHash, choosePlan, h]

theorem optimal (stream hash : Bool) (a b : Nat) :
    match pick stream hash a b with
    | none => stream = false ∧ hash = false
    | some false => stream = true ∧ (hash = true → a ≤ b)
    | some true => hash = true ∧ (stream = true → b < a) := by
  rw [equivalent]
  cases stream <;> cases hash <;> by_cases h : b < a <;>
    simp [choosePlan, h] <;> omega

end Cost.Strategy
