import DecisionRust
import src.engine.Cost

/-! K16. The same Rust subtraction guard gates work, arena growth and
the atomic loan. A successful CAS is one reservation in the abstract
history. Atomics, the Vec capacity contract, Drop and the placement of
charges are separate implementation obligations. -/
namespace Cost.Governor

theorem counterroom : Captured.room 2 1 3 = true := by decide

def charge (cap used amount : Nat) : Option Nat :=
  if Captured.room used amount cap then some (used + amount) else none

theorem boundary (cap used amount : Nat) :
    Captured.room used amount cap ↔ used + amount ≤ cap := by
  simp only [Captured.room, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem exact (cap used amount : Nat) : charge cap used amount = reserve cap used amount := by
  simp [charge, boundary, reserve]

theorem representable (cap used amount : Nat) (small : cap < 2^64)
    (ok : Captured.room used amount cap) : used + amount < 2^64 :=
  Nat.lt_of_le_of_lt ((boundary ..).mp ok) small

theorem sequence_eq (cap used : Nat) (events : List Nat) :
    events.foldlM (charge cap) used = reserveAll cap used events := by
  have same : charge cap = reserve cap := by funext a b; exact exact cap a b
  rw [same]; rfl

theorem trace (cap used : Nat) (events : List Nat) (initial : used ≤ cap) :
    events.foldlM (charge cap) used =
      if used + events.sum ≤ cap then some (used + events.sum) else none := by
  induction events generalizing used with
  | nil => simp [initial]
  | cons x xs ih =>
    rw [List.foldlM_cons, exact, reserve]
    split
    · rename_i h
      simp [ih (used+x) h, Nat.add_assoc]
      rfl
    · rename_i h
      have deny : ¬ used + (x + xs.sum) ≤ cap := by omega
      simp [deny]

theorem pool (cap other bytes held : Nat) (accepted : charge cap other bytes = some held) :
    held ≤ cap ∧ held - bytes = other := by
  rw [exact, reserve] at accepted
  split at accepted <;> simp_all <;> omega

end Cost.Governor
