import DecisionRust
import src.engine.Cost

/-! K21. These bounds cover sample arithmetic on validated 32-bit Pack
intervals. They do not assert statistical representativeness or exact joins. -/
namespace Cost.Sample

theorem counterposition : Captured.stratum 128 0 = 2 := by decide
theorem countermean : Captured.ceilSample 33 = 2 := by decide
theorem counterraise : Captured.useSample 1 4 = true := by decide

def quoteFan (prior sum : Nat) :=
  if Captured.useSample prior (Captured.ceilSample sum)
  then Captured.ceilSample sum else prior

theorem position (width i : Nat) : Captured.stratum width i = midpoint width i := by
  unfold Captured.stratum midpoint
  rw [Nat.add_mul, Nat.mul_assoc, Nat.one_mul]
  omega

theorem inside (width i : Nat) (hw : 0 < width) (hi : i < 32) :
    Captured.stratum width i < width := by
  have h := Nat.mul_le_mul_right width (show 2 * i + 1 ≤ 63 by omega)
  unfold Captured.stratum
  omega

theorem separated (width i : Nat) (hw : 32 ≤ width) :
    Captured.stratum width i < Captured.stratum width (i+1) := by
  rw [position, position]
  unfold midpoint
  rw [Nat.add_mul, Nat.one_mul]
  omega

theorem machine (width i sum : Nat) (hw : width < 2^32)
    (hi : i < 32) (hs : sum ≤ 32 * width) :
    (2 * i + 1) * width < 2^64 ∧ sum + 31 < 2^64 := by
  have h := Nat.mul_le_mul_right width (show 2 * i + 1 ≤ 63 by omega)
  omega

theorem rounded (sum : Nat) : Captured.ceilSample sum = sampledMean sum := by rfl

theorem ceiling (sum : Nat) :
    sum ≤ 32 * Captured.ceilSample sum ∧ 32 * Captured.ceilSample sum < sum + 32 := by
  unfold Captured.ceilSample
  omega

theorem calibrated_eq (prior sum : Nat) : quoteFan prior sum = calibrated prior sum := by
  unfold quoteFan calibrated Captured.useSample
  rw [rounded]
  simp only [decide_eq_true_eq]
  split <;> omega

theorem bounded (width prior sum : Nat) (hp : prior ≤ width) (hs : sum ≤ 32 * width) :
    prior ≤ quoteFan prior sum ∧ quoteFan prior sum ≤ width := by
  rw [calibrated_eq]
  unfold calibrated sampledMean
  omega

theorem constant (prior fan : Nat) (h : prior ≤ fan) :
    quoteFan prior (32 * fan) = fan := by
  rw [calibrated_eq]
  unfold calibrated sampledMean
  omega

end Cost.Sample
