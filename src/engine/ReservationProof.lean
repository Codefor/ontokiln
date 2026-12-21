import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP08

theorem reservation (reserved : Option Nat) (s p o : Nat) :
    Captured.allowDerived reserved s p o = ContractDecisions.allowDerived reserved p := by
  rfl

theorem chain_length (count : Nat) : Captured.assetLimit count = false ↔ count > 32 := by
  simp [Captured.assetLimit]

theorem counter08 : Captured.allowDerived (some 2) 1 2 3 = false := by decide

end CoreV4.AP08
