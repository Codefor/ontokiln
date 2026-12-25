import DecisionRust
import src.engine.Cost

/-! K15. Pack interval access, repeat cost before saturation, packed hash
payload. Input fanout is a forecast. K1 bounds the two actual searches.
Widths and IDs rely on the validated Pack and its 32-bit representation. -/
namespace Cost.Forecast

theorem counterturns : Captured.frontierLimit 19 = 1 := by decide

theorem fixpoint (free : Nat) : Captured.frontierLimit free = frontierLimit free := rfl

theorem rounds (free facts : Nat) (fits : facts * 20 ≤ free) :
    roundsLimit true facts ≤ Captured.frontierLimit free := by
  simp [roundsLimit, Captured.frontierLimit]
  omega

theorem counterprice : Captured.accessCost 3 7 = 13 := by decide
theorem counterrepeat : Captured.repeatCost 3 7 = 21 := by decide
theorem counterwords : Captured.hashWords 4 = 24 := by decide

theorem counterhead :
    Captured.probePackHead 4 99 99 1 2 3 = true ∧
      Captured.probePackHead 4 99 4 1 2 3 = false := by decide

theorem interval (n width : Nat) :
    Captured.accessCost (boundProbes n) width = work true n width := rfl

/-- The guard is evaluated after head validation. It constrains only Pack
membership, which is independent of membership in the request's own output. -/
theorem head_domain (terms defaultGraph g s p o : Nat) :
    Captured.probePackHead terms defaultGraph g s p o = true ↔
      packQuad terms defaultGraph (g, s, p, o) := by
  simp [Captured.probePackHead, packQuad, and_assoc, and_comm, and_left_comm]

theorem head_exclusion (terms defaultGraph g s p o : Nat)
    (visible : List (Nat × Nat × Nat × Nat))
    (valid : ∀ q ∈ visible, packQuad terms defaultGraph q) :
    (if Captured.probePackHead terms defaultGraph g s p o then
      decide ((g, s, p, o) ∈ visible) else false) =
      decide ((g, s, p, o) ∈ visible) := by
  by_cases member : (g, s, p, o) ∈ visible
  · simp [member, (head_domain terms defaultGraph g s p o).mpr (valid _ member)]
  · simp [member]

theorem batch (n parents width : Nat) :
    Captured.repeatCost parents (Captured.accessCost (boundProbes n) width) =
      seekBatch n parents width := rfl

theorem hash_bytes (rows : Nat) : 4 * Captured.hashWords rows = hashPayload rows := by
  unfold Captured.hashWords hashPayload
  omega

theorem machine (rows probes : Nat) (h : rows < 2^32) (k : probes ≤ 33) :
    Captured.hashWords rows < 2^64 ∧ Captured.accessCost probes rows < 2^64 := by
  unfold Captured.hashWords Captured.accessCost
  omega

theorem widened (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    Captured.repeatCost a b < 2^128 := by
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb))
    (by decide)

end Cost.Forecast
