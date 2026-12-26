import DecisionRust
import src.engine.Cost
import crates.compiler.src.v4_materialize.governed.HeadRunsProof
import crates.compiler.src.v4_materialize.governed.ForecastProof

namespace Cost.HeadBlocks

private theorem insert_perm (key : Nat → Nat) (row : Nat) (rows : List Nat) :
    (Captured.headBlockInsert key row rows).Perm (row :: rows) := by
  induction rows with
  | nil => simp [Captured.headBlockInsert]
  | cons before rest ih =>
    simp only [Captured.headBlockInsert]
    split
    · exact (ih.cons before).trans (List.Perm.swap row before rest)
    · exact List.Perm.refl _

private theorem insert_ordered (key : Nat → Nat) (row : Nat) (rows : List Nat)
    (ordered : rows.Pairwise fun a b => key b ≤ key a) :
    (Captured.headBlockInsert key row rows).Pairwise fun a b => key b ≤ key a := by
  induction rows with
  | nil => simp [Captured.headBlockInsert]
  | cons before rest ih =>
    obtain ⟨after, sorted⟩ := List.pairwise_cons.mp ordered
    simp only [Captured.headBlockInsert, Captured.headBlockShift, decide_eq_true_eq]
    split
    · rename_i shift
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih sorted⟩
      intro candidate member
      have member' := (insert_perm key row rest).mem_iff.mp member
      rcases List.mem_cons.mp member' with rfl | inRest
      · omega
      · exact after _ inRest
    · rename_i remain
      apply List.pairwise_cons.mpr
      refine ⟨?_, ordered⟩
      intro candidate member
      rcases List.mem_cons.mp member with rfl | inRest
      · omega
      · have below := after _ inRest
        omega

/-- The installed ranks visit the original positions in sorted GSPO order. -/
theorem rank_order (key : Nat → Nat) (rows : List Nat) :
    (Captured.headBlockRanks key rows).Pairwise fun a b => key b ≤ key a := by
  have ordered (input initial : List Nat)
      (h : initial.Pairwise fun a b => key b ≤ key a) :
      (input.foldl (fun ranks row => Captured.headBlockInsert key row ranks) initial).Pairwise
        fun a b => key b ≤ key a := by
    induction input generalizing initial with
    | nil => exact h
    | cons row rest ih =>
      exact ih _ (insert_ordered key row initial h)
  exact ordered rows [] (by simp)

/-- Turning the rank order around to put smaller keys first is immaterial
to membership. The Rust installations overwrite only link words. -/
theorem rank_perm (key : Nat → Nat) (rows : List Nat) :
    (Captured.headBlockRanks key rows).Perm rows := by
  have perm (input initial : List Nat) :
      (input.foldl (fun ranks row => Captured.headBlockInsert key row ranks) initial).Perm
        (input ++ initial) := by
    induction input generalizing initial with
    | nil => simp
    | cons row rest ih =>
      exact (ih _).trans (((insert_perm key row initial).append_left rest).trans
        (List.perm_middle (a := row) (l₁ := rest) (l₂ := initial)))
  simpa [Captured.headBlockRanks] using perm rows []

theorem counterblockrank : Captured.headBlockRanks id [3, 1, 2, 1] = [3, 2, 1, 1] := by decide

private theorem search_agrees (left right : Nat → Nat) (target begin endAt fuel : Nat)
    (agree : ∀ i, begin ≤ i → i < endAt → left i = right i) :
    ∀ low high, begin ≤ low → high ≤ endAt →
      Captured.headPrefixSearch left target fuel low high =
        Captured.headPrefixSearch right target fuel low high := by
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih =>
    intro low high startWithin endWithin
    by_cases active : low < high
    · let mid := low + (high - low) / 2
      have within := agree mid (by dsimp [mid]; omega) (by dsimp [mid]; omega)
      have rightHalf := ih (mid + 1) high (by dsimp [mid]; omega) endWithin
      have leftHalf := ih low mid startWithin (by dsimp [mid]; omega)
      let finish (f : Nat → Nat) :=
        if Captured.headPrefixHit (f mid) target then (true, 1)
        else
          let part := if Captured.headPrefixRight (f mid) target then
            Captured.headPrefixSearch f target fuel (mid + 1) high
          else Captured.headPrefixSearch f target fuel low mid
          (part.1, part.2 + 1)
      calc
        Captured.headPrefixSearch left target (fuel + 1) low high = finish left := by
          simp [Captured.headPrefixSearch, active, mid, finish]
        _ = finish right := by
          dsimp only [finish]
          rw [within, rightHalf, leftHalf]
        _ = Captured.headPrefixSearch right target (fuel + 1) low high := by
          simp [Captured.headPrefixSearch, active, mid, finish]
    · simp [Captured.headPrefixSearch, active]

/-- Binary search of a sorted block or run can start at any slab position.
The keys before that position need satisfy no ordering property. -/
theorem range_search (key : Nat → Nat) (target fuel begin endAt : Nat)
    (ordered : ∀ i j, begin ≤ i → i ≤ j → j < endAt → key i ≤ key j)
    (fits : endAt - begin < 2^fuel) :
    let found := Captured.headPrefixSearch key target fuel begin endAt
    (found.1 = true ↔ ∃ i, begin ≤ i ∧ i < endAt ∧ key i = target) ∧ found.2 ≤ fuel := by
  let padded i := key (max begin i)
  have agree : ∀ i, begin ≤ i → i < endAt → key i = padded i := by
    intro i lo _
    simp [padded, Nat.max_eq_right lo]
  by_cases range : begin < endAt
  · have sorted : ∀ i j, i ≤ j → j < endAt → padded i ≤ padded j := by
      intro i j le hi
      apply ordered <;> omega
    have result := Cost.HeadRuns.search padded target fuel endAt begin endAt sorted (Nat.le_refl _) fits
    have same := search_agrees key padded target begin endAt fuel agree begin endAt
      (Nat.le_refl _) (Nat.le_refl _)
    have members : (∃ i, begin ≤ i ∧ i < endAt ∧ padded i = target) ↔
        ∃ i, begin ≤ i ∧ i < endAt ∧ key i = target := by
      constructor <;> rintro ⟨i, lo, hi, h⟩
      · exact ⟨i, lo, hi, (agree i lo hi).trans h⟩
      · exact ⟨i, lo, hi, (agree i lo hi).symm.trans h⟩
    simpa only [same, members] using result
  · have noTarget : ¬ ∃ i, begin ≤ i ∧ i < endAt ∧ key i = target := by
      rintro ⟨i, lo, hi, _⟩
      omega
    cases fuel <;> simp [Captured.headPrefixSearch, range, noTarget]

/-- The initial and final writes each cost one block. Insertion carries
one key read, up to two operations per preceding rank and one final write. -/
theorem build_charge :
    2 * Captured.headBlockSize +
      (Captured.headBlockSize - 1) * (Captured.headBlockSize + 2) ≤
      Captured.headBlockBuildWork := by decide

theorem counterblockwork : Captured.headBlockBuildWork = 1120 := by decide

/-- Six comparisons suffice for each complete block. The residual rows
and the separate newest-row probe fit the block-size allowance. -/
theorem blocked_probe_price (capacity rows visits : Nat) (fits : rows ≤ capacity)
    (visitsFit : visits ≤ rows / 32 * 6 + 32) :
    visits ≤ Captured.headBlockProbePrice capacity := by
  have blocks : rows / 32 ≤ capacity / 32 := Nat.div_le_div_right fits
  have bound := Nat.le_max_left (capacity / 32 * 6 + 32) (256 - 1)
  change visits ≤ max (capacity / 32 * 6 + 32) 255
  omega

theorem ordered_probe_price (capacity visits : Nat) (fits : visits ≤ 1 + 2 * 32) :
    visits ≤ Captured.headBlockProbePrice capacity := by
  have bound := Nat.le_max_right (capacity / 32 * 6 + 32) (256 - 1)
  change visits ≤ max (capacity / 32 * 6 + 32) 255
  omega

private theorem sum_visits (maximum : Nat) (visits : List Nat)
    (bound : ∀ n ∈ visits, n ≤ maximum) : visits.sum ≤ visits.length * maximum := by
  induction visits with
  | nil => simp
  | cons v rest ih =>
    have small := bound v (by simp)
    have remaining := ih (fun n mem => bound n (by simp [mem]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Before the index threshold, each attempted head can encounter only
one candidate per earlier successful append. Once the threshold is
possible, the remaining visits and the one-time block charges are priced
separately. Duplicate probes may have no corresponding append. -/
theorem attempted_upper (attempts capacity early installs : Nat) (late : List Nat)
    (threshold : 256 < attempts) (room : 256 ≤ capacity)
    (initial : early ≤ Captured.headProbeUpper 256 capacity)
    (steps : late.length ≤ attempts - 256)
    (each : ∀ visits ∈ late, visits ≤ Captured.headBlockProbePrice capacity)
    (installed : installs ≤ capacity / 32) :
    early + late.sum + installs * Captured.headBlockBuildWork ≤
      Captured.headBlockProbeUpper attempts capacity := by
  have sum := sum_visits (Captured.headBlockProbePrice capacity) late each
  have all := Nat.mul_le_mul_right (Captured.headBlockProbePrice capacity) steps
  have installed' := Nat.mul_le_mul_right Captured.headBlockBuildWork installed
  simp [Captured.headBlockProbeUpper, Captured.headBlockCutoff, Captured.headBlockSize,
    Nat.min_eq_right (by omega : 256 ≤ attempts), show ¬ attempts - 256 = 0 by omega,
    show ¬ capacity < 256 by omega]
  omega

/-- The row capacity is bounded by the u32-addressed slab. Both products
and their sum are representable before the final u64 conversion. -/
theorem widened_price (attempts capacity : Nat)
    (a : attempts < 2^64) (c : capacity < 2^32) :
    Captured.headBlockProbeUpper attempts capacity < 2^128 := by
  change (if attempts - min attempts 256 = 0 ∨ capacity < 256
    then Captured.headProbeUpper attempts capacity
    else Captured.headProbeUpper (min attempts 256) capacity +
      (attempts - min attempts 256) * Captured.headBlockProbePrice capacity +
      capacity / 32 * 1120) < 2^128
  split
  · exact (Cost.Forecast.head_visit_widened attempts capacity a (by omega)).2
  · rename_i wide
    have late : 256 ≤ attempts := by omega
    have many : 256 ≤ capacity := by omega
    have blocks : capacity / 32 ≤ capacity := Nat.div_le_self ..
    have probeBound : Captured.headBlockProbePrice capacity ≤ 2^35 := by
      change max (capacity / 32 * 6 + 32) 255 ≤ 2^35
      omega
    have early : Captured.headProbeUpper 256 capacity = 32640 := by
      simp [Captured.headProbeUpper, Nat.min_eq_left many]
    rw [Nat.min_eq_right late, early]
    have probes := Nat.mul_le_mul (by omega : attempts - 256 ≤ 2^64) probeBound
    have installs := Nat.mul_le_mul_right 1120 (by omega : capacity / 32 ≤ 2^32)
    omega

/-- The prefix plus installation and a full indexed probe fits the
forecast. If that request cannot be served, the fallback meter is
already below the forecast, regardless of whether it stops or succeeds. -/
theorem unpaid_install_capped (spent nextInstall limit forecast charged : Nat)
    (prefixFits : spent + nextInstall ≤ forecast)
    (unaffordable : limit < spent + nextInstall)
    (metered : charged ≤ limit) :
    charged ≤ forecast := by omega

end Cost.HeadBlocks
