import DecisionRust
import src.engine.Cost
import crates.compiler.src.v4_materialize.governed.GovernorProof

/-! K24. The first attempt and the binding pass share one lease and
one work counter. The execution reset is checked separately by the
source projection and by failure, result and allocation regressions. -/
namespace Cost.Recovery

theorem counterreclaim : Captured.reclaimable 9 2 30 30 = true := by decide
theorem counterwater : Captured.raisePeak 9 2 = false := by decide

def accept (scratch smaller need held used quote cap : Nat) :=
  Captured.reclaimable scratch smaller need held && Captured.room used quote cap

theorem admission (scratch smaller need held used quote cap : Nat) :
    accept scratch smaller need held used quote cap =
      mayReplan scratch smaller need held used quote cap := by
  apply Bool.eq_iff_iff.mpr
  simp [accept, Captured.reclaimable, mayReplan, Governor.boundary, and_assoc]

theorem remaining (scratch smaller need held used quote cap : Nat)
    (ok : accept scratch smaller need held used quote cap) :
    used ≤ cap ∧ quote ≤ cap - used ∧ need ≤ held ∧ smaller < scratch := by
  rw [admission, mayReplan, decide_eq_true_eq] at ok
  omega

def high (prior current : Nat) :=
  if Captured.raisePeak prior current then current else prior

theorem peak (prior current : Nat) : high prior current = reusePeak prior current := by
  unfold high reusePeak Captured.raisePeak
  simp only [decide_eq_true_eq]
  split <;> omega

theorem held (prior current budget : Nat) (a : prior ≤ budget) (b : current ≤ budget) :
    prior ≤ high prior current ∧ high prior current ≤ budget := by
  rw [peak]; unfold reusePeak; omega

theorem restart (cap used : Nat) (first second : List Nat)
    (prefixOk : first.foldlM (Governor.charge cap) 0 = some used) :
    second.foldlM (Governor.charge cap) used = retryCharge cap first second := by
  unfold retryCharge
  rw [← Governor.sequence_eq, List.foldlM_append, prefixOk]
  rfl

theorem together (cap used : Nat) (first second : List Nat)
    (prefixOk : first.foldlM (Governor.charge cap) 0 = some used) :
    second.foldlM (Governor.charge cap) used =
    if first.sum + second.sum ≤ cap then some (first.sum + second.sum) else none := by
  rw [restart cap used first second prefixOk, retryCharge, ← Governor.sequence_eq,
      Governor.trace cap 0 _ (Nat.zero_le _)]
  simp [List.sum_append]

end Cost.Recovery
