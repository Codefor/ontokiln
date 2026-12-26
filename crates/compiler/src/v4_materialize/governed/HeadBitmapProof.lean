import DecisionRust
import crates.compiler.src.v4_materialize.governed.ForecastProof

/-! K15. An indexed rule head is fixed in graph, subject and predicate.
Pack IDs and normalized task-local IDs occupy one bounded domain.
The capture checks the extent, append and migration order in Rust.
The proof models word addresses and operations, with slab construction
and the source of valid IDs checked by their respective contracts. -/
namespace Cost.HeadBitmap

theorem fixed_prefix (first : Captured.HeadBitmapPrefix) (rest : List Captured.HeadBitmapPrefix)
    (accepted : Captured.headBitmapPrefix first rest = true) :
    ∃ g s p : Nat, ∀ head ∈ first :: rest, head = (some g, some s, some p) := by
  rcases first with ⟨g, s, p⟩
  cases g <;> cases s <;> cases p <;>
    simp only [Captured.headBitmapPrefix, Bool.false_eq_true] at accepted
  rename_i g s p
  refine ⟨g, s, p, ?_⟩
  intro head member
  rcases List.mem_cons.mp member with rfl | tail
  · rfl
  have checked := (List.all_eq_true.mp accepted) head tail
  rcases head with ⟨g', s', p'⟩
  cases g' <;> cases s' <;> cases p' <;> simp_all

theorem word_bound (terms extra heads scratch rows key : Nat)
    (vocabulary : key < terms + extra) (scratchFits : heads ≤ scratch)
    (bitmapFits : Captured.headBitmapWords terms extra ≤ heads + rows) :
    Captured.headBitmapSlot heads scratch (key / 32) < scratch + 5 * rows := by
  unfold Captured.headBitmapWords at bitmapFits
  unfold Captured.headBitmapSlot
  split <;> omega

theorem disjoint_from_facts (heads scratch word row column : Nat)
    (scratchFits : heads ≤ scratch) (field : 1 ≤ column ∧ column ≤ 4) :
    Captured.headBitmapSlot heads scratch word ≠ scratch + 5 * row + column := by
  unfold Captured.headBitmapSlot
  split <;> omega

theorem distinct_slots (heads scratch a b : Nat) (ne : a ≠ b)
    (scratchFits : heads ≤ scratch) :
    Captured.headBitmapSlot heads scratch a ≠ Captured.headBitmapSlot heads scratch b := by
  unfold Captured.headBitmapSlot
  split <;> split <;> omega

theorem mask_bit (key i : Nat) : (Captured.headBitmapMask key).getLsbD i =
    decide (i = key % 32) := by
  simp only [Captured.headBitmapMask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases h : i = key % 32
  · subst i
    simp [Nat.mod_lt key (by decide : 0 < 32)]
  · simp [h]
    intro within
    omega

theorem fresh_bit (word : BitVec 32) (key : Nat) :
    Captured.headBitmapFresh word key = word.getLsbD (key % 32) := by
  have masked : word &&& Captured.headBitmapMask key =
      if word.getLsbD (key % 32) then Captured.headBitmapMask key else 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i _
    simp only [BitVec.getLsbD_and, mask_bit]
    by_cases eq : i = key % 32
    · subst i
      cases word.getLsbD (key % 32) <;> simp [mask_bit]
    · split <;> simp [eq, mask_bit]
  have nonzero : Captured.headBitmapMask key ≠ 0 := by
    intro zero
    have h := congrArg (fun w : BitVec 32 => w.getLsbD (key % 32)) zero
    simp [mask_bit] at h
  cases hit : word.getLsbD (key % 32)
  · simp [Captured.headBitmapFresh, masked, hit]
  · simp [Captured.headBitmapFresh, masked, hit]
    exact nonzero

theorem clear_preserves (word : BitVec 32) (key i : Nat) :
    (Captured.headBitmapClear word key).getLsbD i =
      if i = key % 32 then false else word.getLsbD i := by
  simp only [Captured.headBitmapClear, BitVec.getLsbD_and, BitVec.getLsbD_not, mask_bit]
  by_cases equal : i = key % 32
  · simp [equal]
  · by_cases within : i < 32
    · simp [equal, within]
    · simp [equal, within, BitVec.getLsbD_of_ge word i (by omega : 32 ≤ i)]

private def bitmapAddress (heads scratch key : Nat) : Nat :=
  Captured.headBitmapSlot heads scratch (key / 32)

private def record (heads scratch : Nat) (cells : Nat → BitVec 32) (key : Nat) :
    Nat → BitVec 32 :=
  fun i => if i = bitmapAddress heads scratch key then Captured.headBitmapClear (cells i) key else cells i

theorem record_exactly (heads scratch key query : Nat) (cells : Nat → BitVec 32)
    (scratchFits : heads ≤ scratch) :
    Captured.headBitmapFresh (record heads scratch cells key (bitmapAddress heads scratch query)) query =
      if key = query then false
      else Captured.headBitmapFresh (cells (bitmapAddress heads scratch query)) query := by
  simp only [record, fresh_bit]
  by_cases same : bitmapAddress heads scratch query = bitmapAddress heads scratch key
  · rw [ite_eq_left same, clear_preserves]
    have word : query / 32 = key / 32 := by
      by_cases eq : query / 32 = key / 32
      · exact eq
      · exact False.elim (distinct_slots heads scratch _ _ eq scratchFits same)
    by_cases bit : query % 32 = key % 32
    · have eq : key = query := by omega
      simp [bit, eq]
    · have ne : key ≠ query := by omega
      simp [bit, ne]
  · have ne : key ≠ query := by
      rintro rfl
      exact same rfl
    simp [same, ne]

theorem installation_membership (heads scratch key : Nat) (rows : List Nat)
    (scratchFits : heads ≤ scratch) :
    Captured.headBitmapFresh
      (rows.foldl (record heads scratch) (fun _ => 4294967295#32)
        (bitmapAddress heads scratch key)) key = decide (key ∉ rows) := by
  have builds (keys : List Nat) (cells : Nat → BitVec 32) :
      Captured.headBitmapFresh
        (keys.foldl (record heads scratch) cells (bitmapAddress heads scratch key)) key =
        if key ∈ keys then false else Captured.headBitmapFresh (cells (bitmapAddress heads scratch key)) key := by
    induction keys generalizing cells with
    | nil => simp
    | cons head tail ih =>
      simp only [List.foldl_cons, ih, record_exactly _ _ _ _ _ scratchFits, List.mem_cons]
      by_cases first : key = head
      · simp [first]
      · by_cases later : key ∈ tail
        · simp [first, later]
        · have reverse : head ≠ key := fun eq => first eq.symm
          simp [first, reverse, later]
  rw [builds, fresh_bit]
  have full : (4294967295#32).getLsbD (key % 32) = true := by
    have ones : (4294967295#32) = ~~~(0#32) := by decide
    rw [ones, BitVec.getLsbD_not]
    simp [Nat.mod_lt key (by decide : 0 < 32)]
  simp [full]

theorem build_price (words rows : Nat) :
    words + (rows + rows + rows) = Captured.headBitmapCharge words rows := by
  unfold Captured.headBitmapCharge
  omega

theorem attempted_upper (visits : List Nat) (attempts capacity words heads rows : Nat)
    (eligible : 2 ≤ heads) (spills : heads < words)
    (room : Captured.headBitmapCutoff words heads ≤ capacity)
    (reachable : Captured.headBitmapCutoff words heads < attempts)
    (prior : boundedHeadVisits (Captured.headBitmapCutoff words heads) 0 visits)
    (count : visits.length ≤ attempts) (fits : rows ≤ capacity) :
    visits.sum + Captured.headBitmapCharge words rows ≤ Captured.headBitmapUpper attempts capacity words heads := by
  have price := Cost.Forecast.head_visit_trace visits attempts (Captured.headBitmapCutoff words heads) prior count
  simp [Captured.headBitmapUpper, show words ≠ 0 by omega, show ¬ heads < 2 by omega,
    show ¬ words ≤ heads by omega, show ¬ capacity < Captured.headBitmapCutoff words heads by omega,
    show ¬ attempts ≤ Captured.headBitmapCutoff words heads by omega]
  unfold Captured.headBitmapCharge
  omega

theorem unpaid_migration_capped (visits : List Nat)
    (attempts capacity words heads rows other paid limit work : Nat)
    (eligible : 2 ≤ heads) (spills : heads < words)
    (room : Captured.headBitmapCutoff words heads ≤ capacity)
    (reachable : Captured.headBitmapCutoff words heads < attempts)
    (prior : boundedHeadVisits (Captured.headBitmapCutoff words heads) 0 visits)
    (count : visits.length ≤ attempts) (fits : rows ≤ capacity)
    (paidFits : paid ≤ other + visits.sum) (denied : limit < paid + Captured.headBitmapCharge words rows)
    (metered : work ≤ limit) :
    work ≤ other + Captured.headBitmapUpper attempts capacity words heads := by
  have next := attempted_upper visits attempts capacity words heads rows eligible spills room
    reachable prior count fits
  omega

private theorem price_rectangle (attempts capacity : Nat) :
    Captured.headProbeUpper attempts capacity ≤ 2 * (attempts * capacity) := by
  let rise := min attempts capacity
  have first : rise * (rise - 1) ≤ attempts * capacity :=
    Nat.mul_le_mul (Nat.min_le_left ..) (by
      have le : rise ≤ capacity := Nat.min_le_right ..
      omega)
  have second : (attempts - rise) * capacity ≤ attempts * capacity :=
    Nat.mul_le_mul_right capacity (by omega)
  change rise * (rise - 1) / 2 + (attempts - rise) * capacity ≤ 2 * (attempts * capacity)
  omega

theorem machine (attempts capacity words heads : Nat) (a : attempts < 2^64)
    (c : capacity < 2^32) (w : words < 2^32) :
    Captured.headBitmapCharge words capacity < 2^64 ∧
      Captured.headBitmapUpper attempts capacity words heads < 2^128 := by
  have charge : Captured.headBitmapCharge words capacity < 2^64 := by
    unfold Captured.headBitmapCharge
    omega
  refine ⟨charge, ?_⟩
  have rect : ∀ cap ≤ capacity, Captured.headProbeUpper attempts cap ≤ 2^97 := by
    intro cap fits
    have bound := Nat.mul_le_mul (by omega : attempts ≤ 2^64) (by omega : cap ≤ 2^32)
    have price := price_rectangle attempts cap
    omega
  dsimp only [Captured.headBitmapUpper]
  split
  · have price := rect capacity (by omega)
    omega
  · split
    · decide
    · split
      · have price := rect capacity (by omega)
        omega
      · rename_i active
        have fits : Captured.headBitmapCutoff words heads ≤ capacity := by omega
        have price := rect _ fits
        omega

theorem counterbitmapaddress : Captured.headBitmapSlot 4 8 5 = 13 := by decide
theorem counterbitmapcharge : Captured.headBitmapCharge 7 64 = 199 := by decide

end Cost.HeadBitmap
