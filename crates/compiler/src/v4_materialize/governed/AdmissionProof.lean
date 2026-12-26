import DecisionRust
import src.engine.Cost
import crates.compiler.src.v4_materialize.governed.GovernorProof

/-! K26. Quote-based selection runs first. If it finds no offer, the
grouped binding plan can run with its full payload bound and the same
work meter. The optimizer and the payload calculation are separate. -/
namespace Cost.Admission

theorem counterattempt : Captured.tryBlocks true 48 48 5 = true := by decide

theorem boundary (grouped : Bool) (maximum available cap : Nat) :
    Captured.tryBlocks grouped maximum available cap =
      mayTryBlocks grouped maximum available cap := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.tryBlocks, mayTryBlocks, and_assoc]

theorem authorized (grouped : Bool) (maximum available cap : Nat)
    (ok : Captured.tryBlocks grouped maximum available cap) :
    grouped = true ∧ maximum ≤ available ∧ 0 < cap := by
  simpa [boundary, mayTryBlocks] using ok

theorem metered (cap : Nat) (events : List Nat) :
    events.foldlM (Governor.charge cap) 0 =
      if events.sum ≤ cap then some events.sum else none := by
  simpa using Governor.trace cap 0 events (Nat.zero_le cap)

end Cost.Admission
