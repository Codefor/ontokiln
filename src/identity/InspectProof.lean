import DecisionRust
import src.engine.ContractDecisions

namespace CoreV4.AP04

/-- Neither metadata nor the digest depends on a subsequent path lookup. -/
theorem same_image {P H : Type} (decode : List UInt8 → Option P)
    (digest : List UInt8 → H) (bytes : List UInt8) :
    Captured.inspect decode digest bytes = ContractDecisions.inspect decode digest bytes := by
  unfold Captured.inspect ContractDecisions.inspect
  cases decode bytes <;> rfl

theorem bounds (a b size offset body : Nat) :
    (Captured.termRange a b size && Captured.endOfPack offset body) = true ↔
      a < b ∧ b ≤ size ∧ offset = body := by
  simp [Captured.termRange, Captured.endOfPack, and_assoc]

theorem counter04 : Captured.inspect (fun bs => some bs.length) List.length [42] = some (1,1) := by decide

end CoreV4.AP04
