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


theorem counteroverlapbudget :
    Captured.overlapBudget 2048 2048 = true ∧ Captured.overlapBudget 2048 2049 = false := by decide

theorem counteroverlapequal :
    Captured.overlapLeft 7 7 = true ∧ Captured.overlapRight 7 7 = true := by decide

theorem overlap_bound (left right : Nat) :
    Captured.overlapBudget left right = true ↔ left + right ≤ 4096 := by
  simp [Captured.overlapBudget]
  omega

theorem overlap_progress (left right : Nat) :
    (Captured.overlapLeft left right || Captured.overlapRight left right) = true ∧
    ((Captured.overlapLeft left right && Captured.overlapRight left right) = true ↔ left = right) := by
  simp [Captured.overlapLeft, Captured.overlapRight]
  omega

def mergeOverlap (left right : List Nat) : Nat :=
  match left, right with
  | a :: as, b :: bs =>
    if Captured.overlapLeft a b then
      if Captured.overlapRight a b then 1 + mergeOverlap as bs
      else mergeOverlap as (b :: bs)
    else mergeOverlap (a :: as) bs
  | _, _ => 0
termination_by left.length + right.length

private theorem below_keys {a b : Nat} {tail : List Nat} (lo : a < b)
    (sorted : List.Pairwise (· < ·) (b :: tail)) : a ∉ b :: tail := by
  intro member
  rcases List.mem_cons.mp member with same | rest
  · omega
  · have order := (List.pairwise_cons.mp sorted).1 a rest
    omega

private theorem drop_key (xs ys : List Nat) (key : Nat) (absent : key ∉ xs) :
    (xs.filter (fun x => (key :: ys).contains x)) = xs.filter ys.contains := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have different : key ≠ x := fun same => absent (by simp [same])
    have tail : key ∉ xs := fun member => absent (List.mem_cons_of_mem x member)
    rw [List.filter_cons, List.filter_cons, ih tail]
    simp [Ne.symm different]

theorem merge_overlap (left right : List Nat)
    (sortedLeft : List.Pairwise (· < ·) left) (sortedRight : List.Pairwise (· < ·) right) :
    mergeOverlap left right = (left.filter right.contains).length := by
  cases left with
  | nil => simp [mergeOverlap]
  | cons a as =>
    cases right with
    | nil =>
      have empty (xs : List Nat) : xs.filter ([] : List Nat).contains = [] := by
        induction xs with
        | nil => rfl
        | cons x xs ih => exact ih
      simp [mergeOverlap, empty]
    | cons b bs =>
      have sl := (List.pairwise_cons.mp sortedLeft).2
      have sr := (List.pairwise_cons.mp sortedRight).2
      by_cases ab : a ≤ b
      · by_cases ba : b ≤ a
        · have same : a = b := by omega
          subst b
          have absent : a ∉ as := by
            intro member
            have order := (List.pairwise_cons.mp sortedLeft).1 a member
            omega
          simp only [mergeOverlap, Captured.overlapLeft, Captured.overlapRight, Nat.le_refl,
            decide_true, ite_true, List.filter_cons, List.contains_cons, BEq.rfl,
            Bool.true_or, List.length_cons]
          rw [drop_key as bs a absent, merge_overlap as bs sl sr]
          omega
        · have absent := below_keys (Nat.lt_of_not_ge ba) sortedRight
          have miss : (b :: bs).contains a = false := by simpa using absent
          simp only [mergeOverlap, Captured.overlapLeft, Captured.overlapRight, ab, ba,
            decide_true, decide_false, ite_true, List.filter_cons, miss]
          exact merge_overlap as (b :: bs) sl sortedRight
      · have absent := below_keys (Nat.lt_of_not_ge ab) sortedLeft
        rw [drop_key (a :: as) bs b absent]
        simp only [mergeOverlap, Captured.overlapLeft, ab, decide_false]
        exact merge_overlap (a :: as) bs sortedLeft sr
termination_by left.length + right.length


theorem counterbucketentry : Captured.countBucketEntry 3 = 4 := by decide

theorem counterbucketprobe : Captured.hashProbeWork 4 7 = 11 := by decide

/-- One histogram cell, on keys mapped by the shared execution bucket function. -/
def bucketEntries (key : Nat) (build : List Nat) (initial : Nat) : Nat :=
  build.foldl (fun n k => if k == key then Captured.countBucketEntry n else n) initial

theorem bucket_entries (key : Nat) (build : List Nat) (initial : Nat) :
    bucketEntries key build initial = initial + (build.filter (· == key)).length := by
  induction build generalizing initial with
  | nil => simp [bucketEntries]
  | cons k rest ih =>
    change bucketEntries key rest
        (if k == key then Captured.countBucketEntry initial else initial) = _
    rw [ih]
    by_cases eq : k == key
    · simp only [eq, ite_true, List.filter_cons, List.length_cons, Captured.countBucketEntry]
      omega
    · simp [eq]

/-- The quote adds one head lookup per probe and all physical chain entries,
including entries for other keys colliding in the same bucket. -/
theorem hash_probe_quote (build probe : List Nat) :
    Captured.hashProbeWork probe.length
      (probe.foldl (fun total key => total + bucketEntries key build 0) 0) =
        (probe.map (fun key => 1 + (build.filter (· == key)).length)).sum := by
  have accum (keys : List Nat) (initial : Nat) :
      keys.foldl (fun total key => total + bucketEntries key build 0) initial =
        initial + (keys.map (fun key => (build.filter (· == key)).length)).sum := by
    induction keys generalizing initial with
    | nil => simp
    | cons key rest ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, bucket_entries, Nat.zero_add]
      omega
  rw [accum]
  induction probe with
  | nil => rfl
  | cons key rest ih =>
    simp only [Captured.hashProbeWork, Nat.zero_add, List.length_cons, List.map_cons,
      List.sum_cons] at ih ⊢
    omega

theorem hash_probe_machine (left right visits : Nat)
    (window : Captured.overlapBudget left right = true) (visits_le : visits ≤ left * right) :
    right < 2 ^ 16 ∧ Captured.hashProbeWork left visits < 2 ^ 64 := by
  have cap := (overlap_bound left right).mp window
  have maxVisits : visits ≤ 4096 * 4096 :=
    Nat.le_trans visits_le (Nat.mul_le_mul (by omega) (by omega))
  simp only [Captured.hashProbeWork]
  omega

/-- Each left advance prices its row. When merging ends, the same cursor
supplies exactly the unread suffix. -/
def splitProbePrefix (left right : List Nat) : List Nat × List Nat :=
  match left, right with
  | a :: as, b :: bs =>
    if Captured.overlapLeft a b then
      let rest := if Captured.overlapRight a b then splitProbePrefix as bs
        else splitProbePrefix as (b :: bs)
      (a :: rest.1, rest.2)
    else splitProbePrefix (a :: as) bs
  | _, _ => ([], left)
termination_by left.length + right.length

theorem split_probe_prefix (left right : List Nat) :
    (splitProbePrefix left right).1 ++ (splitProbePrefix left right).2 = left := by
  cases left with
  | nil => simp [splitProbePrefix]
  | cons a as =>
    cases right with
    | nil => simp [splitProbePrefix]
    | cons b bs =>
      by_cases ab : Captured.overlapLeft a b
      · by_cases ba : Captured.overlapRight a b
        · simpa [splitProbePrefix, ab, ba] using
            congrArg (List.cons a) (split_probe_prefix as bs)
        · simpa [splitProbePrefix, ab, ba] using
            congrArg (List.cons a) (split_probe_prefix as (b :: bs))
      · simpa [splitProbePrefix, ab] using split_probe_prefix (a :: as) bs
termination_by left.length + right.length
/-- The transpose reads the left input twice and the right input once.
The original window still fits, and the right side still bounds the table. -/
def transposedWindow (left right : Nat) : Bool :=
  decide (left ≤ 4096) && decide (right ≤ 4096) && decide (right ≤ 8192 - 2 * left)

theorem transposed_window_bound (left right : Nat) :
    transposedWindow left right = true ↔
      right ≤ 4096 ∧ 2 * left + right ≤ 8192 := by
  simp only [transposedWindow, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem captured_transposed_window (left right : Nat) :
    Captured.transposedOverlapBudget left right = transposedWindow left right := by rfl

theorem counter_transposed_capture :
    Captured.transposedOverlapBudget 1164 4000 = true ∧
    Captured.transposedOverlapBudget 2049 4096 = false ∧
    Captured.transposedOverlapBudget 1 4097 = false := by decide

theorem transposed_hash_machine (left right visits : Nat)
    (window : Captured.transposedOverlapBudget left right = true)
    (bound : visits ≤ left * right) :
    left < 2 ^ 16 ∧ Captured.hashProbeWork left visits < 2 ^ 64 := by
  rw [captured_transposed_window, transposed_window_bound] at window
  have maxVisits : visits ≤ 4096 * 4096 :=
    Nat.le_trans bound (Nat.mul_le_mul (by omega) window.1)
  simp only [Captured.hashProbeWork]
  omega

theorem transposed_preserves_window (left right : Nat)
    (old : left + right ≤ 4096) : transposedWindow left right = true := by
  rw [transposed_window_bound]
  omega

theorem counter_transposed_window :
    transposedWindow 1164 4000 = true ∧
    transposedWindow 2048 4096 = true ∧
    transposedWindow 2049 4096 = false ∧
    transposedWindow 1 4097 = false := by decide

/-- For every probe, count all build entries in its bucket. -/
def bucketWeight (probe build : List Nat) : Nat :=
  (probe.map (fun key => (build.filter (· == key)).length)).sum

private theorem bucket_weight_add_build (probe build : List Nat) (key : Nat) :
    bucketWeight probe (key :: build) =
      (probe.filter (· == key)).length + bucketWeight probe build := by
  induction probe with
  | nil => simp [bucketWeight]
  | cons head tail ih =>
    change ((key :: build).filter (· == head)).length + bucketWeight tail (key :: build) =
      ((head :: tail).filter (· == key)).length +
        ((build.filter (· == head)).length + bucketWeight tail build)
    rw [ih]
    by_cases eq : key = head
    · simp [eq]
      omega
    · have rev : head ≠ key := Ne.symm eq
      simp [eq, rev]
      omega

theorem bucket_weight_transpose (probe build : List Nat) :
    bucketWeight probe build = bucketWeight build probe := by
  induction probe with
  | nil =>
    have zero : ∀ xs : List Nat, bucketWeight xs [] = 0 := by
      intro xs
      induction xs with
      | nil => rfl
      | cons _ rest ih =>
        change 0 + bucketWeight rest [] = 0
        simpa using ih
    exact (zero build).symm
  | cons key tail ih =>
    rw [bucket_weight_add_build, ← ih]
    rfl

end Cost.Sample
