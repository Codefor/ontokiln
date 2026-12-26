import DecisionRust
import src.engine.Cost

/-! K21. These bounds cover sample arithmetic on validated 32-bit Pack
intervals. They do not assert statistical representativeness or exact joins. -/
namespace Cost.Sample

theorem counterposition : Captured.stratum 128 0 = 2 := by decide
theorem countermean : Captured.ceilSample 33 = 2 := by decide
theorem counterraise : Captured.useSample 1 4 = true := by decide

theorem countersingleton :
    Captured.singletonWitness 0 = false ∧ Captured.singletonWitness 1 = true ∧
    Captured.singletonWitness 2 = false := by decide

theorem middle_gate (physical : Nat) :
    Captured.singletonWitness physical = oneWitness physical := rfl

theorem middle_witness (rows : List α) :
    Captured.singletonWitness rows.length = true ↔ ∃ row, rows = [row] := by
  rw [middle_gate]
  simp only [oneWitness, decide_eq_true_eq]
  cases rows with
  | nil => simp
  | cons row tail =>
    cases tail <;> simp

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

theorem counterprefixlimit :
    Captured.correlatedPrefix 512 = true ∧ Captured.correlatedPrefix 513 = false := by decide

theorem counterprefixstrata :
    Captured.exactPrefix true 128 = true ∧ Captured.exactPrefix true 129 = false := by decide

theorem counterprefixhash :
    Captured.partialPrefix 512 32 = true ∧ Captured.partialPrefix 128 128 = false := by decide

theorem prefix_hash_gate (width probes : Nat) :
    Captured.partialPrefix width probes = true ↔ probes < width := by
  simp [Captured.partialPrefix]

theorem exact_prefix_gate (correlated : Bool) (width : Nat) :
    Captured.exactPrefix correlated width = true ↔ correlated ∧ width ≤ 128 := by
  simp [Captured.exactPrefix]

/-- An extended prefix stays within the fixed midpoint sample. The sampled
positions are valid. Their measured mean need not be the population mean. -/
theorem extended_prefix (width : Nat) (larger : 128 < width) (cap : width ≤ 512) :
    Captured.correlatedPrefix width = true ∧ Captured.exactPrefix true width = false ∧
      (∀ i, i < 32 → Captured.stratum width i < width) := by
  have positive : 0 < width := by omega
  refine ⟨?_, ?_, fun i hi => inside width i positive hi⟩
  · simp [Captured.correlatedPrefix, positive, cap]
  · simp [Captured.exactPrefix, Nat.not_le.mpr larger]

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

theorem counterscale : Captured.scaleSample 11 3 = 2 := by decide

def continuations (incoming total : Nat) :=
  if incoming = 0 then 0 else max 1 (Captured.scaleSample incoming total)

theorem batch_eq (incoming total : Nat) :
    continuations incoming total = sampleOutput incoming total := by rfl

theorem sparse (incoming total : Nat) (positive : 0 < incoming) (thin : total ≤ 32) :
    1 ≤ continuations incoming total ∧ continuations incoming total ≤ incoming := by
  have h := Nat.mul_le_mul_left incoming thin
  unfold continuations Captured.scaleSample
  split <;> omega

theorem batch_machine (incoming total : Nat) (h : incoming < 2^64) (s : total < 2^37) :
    incoming * total + 31 < 2^128 := by
  have lim := Nat.mul_le_mul_left incoming (Nat.le_of_lt s)
  omega

theorem dense (incoming fan : Nat) (h : 0 < fan) :
    continuations incoming (32 * fan) = incoming * fan := by
  unfold continuations Captured.scaleSample
  rw [Nat.mul_left_comm incoming 32 fan]
  have bound := Nat.mul_le_mul_left incoming h
  split <;> simp_all <;> omega

end Cost.Sample
