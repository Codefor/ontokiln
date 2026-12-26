import DecisionRust
import crates.compiler.src.v4_materialize.governed.ForecastProof
import crates.compiler.src.v4_materialize.governed.HeadBitmapProof

/-! K15. The Pack supplies sorted physical intervals for the fixed body
predicate. A head with a variable object must have a mandatory body atom
that binds this object from the Pack and cannot receive inferred facts.
Those interval and binding premises are kept separate from the arithmetic
on validated dictionary IDs and the already metered migration. -/
namespace Cost.HeadBucket

private theorem rank_count (xs : List Nat) (rank : Nat → Nat) (cap : Nat)
    (unique : xs.Nodup) (inside : ∀ x ∈ xs, rank x < cap)
    (injective : ∀ x ∈ xs, ∀ y ∈ xs, rank x = rank y → x = y) :
    xs.length ≤ cap := by
  have mapped : (xs.map rank).Nodup := by
    clear inside
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have nd := List.nodup_cons.mp unique
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih nd.2 (fun a ha b hb =>
        injective a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))⟩
      intro member
      obtain ⟨y, hy, eq⟩ := List.mem_map.mp member
      have hx := injective y (List.mem_cons_of_mem _ hy) x (List.mem_cons_self ..) eq
      exact nd.1 (hx ▸ hy)
  have subset : xs.map rank ⊆ List.range cap := by
    intro index member
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp member
    exact List.mem_range.mpr (inside x hx)
  simpa using mapped.length_le_of_subset subset

/-- The captured multiplier is invertible modulo the Rust word width. -/
theorem factor_inverse : (Captured.headBucketFactor * 244002641) % 2^32 = 1 := by decide

theorem low_bits (salt x y bits : Nat) (fits : bits ≤ 32)
    (collision : Captured.headBucketKey salt x (2^bits) =
      Captured.headBucketKey salt y (2^bits)) : x % 2^bits = y % 2^bits := by
  let inverse := 244002641
  have reversible : (Captured.headBucketFactor * inverse) % 2^32 = 1 := factor_inverse
  have dvd : 2^bits ∣ 2^32 := Nat.pow_dvd_pow 2 fits
  have scale : (Captured.headBucketFactor * inverse) % 2^bits = 1 % 2^bits := by
    rw [← Nat.mod_mod_of_dvd _ dvd, reversible]
  have undo (o : Nat) :
      (Captured.headBucketKey salt o (2^bits) * inverse) % 2^bits = (salt ^^^ o) % 2^bits := by
    unfold Captured.headBucketKey
    rw [Nat.mod_mod_of_dvd _ dvd, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod, scale,
      ← Nat.mul_mod, Nat.mul_one]
  have mixed : (salt ^^^ x) % 2^bits = (salt ^^^ y) % 2^bits := by
    rw [← undo, ← undo y, collision]
  rw [Nat.xor_mod_two_pow, Nat.xor_mod_two_pow] at mixed
  have cancel := congrArg (fun z => (salt % 2^bits) ^^^ z) mixed
  simpa [← Nat.xor_assoc] using cancel

private theorem rank_injective (first heads x y : Nat)
    (pos : 0 < heads) (lower : first ≤ x) (lower' : first ≤ y)
    (same : x % heads = y % heads)
    (rank : (x - first) / heads = (y - first) / heads) : x = y := by
  have impossible (a b : Nat) (ha : first ≤ a) (hb : first ≤ b) (ab : a < b)
      (same : b % heads = a % heads)
      (rank : (a - first) / heads = (b - first) / heads) : False := by
    have dvd : heads ∣ b - a := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq same)
    have distance := Nat.le_of_dvd (by omega : 0 < b - a) dvd
    have floor := Nat.mul_div_le (a - first) heads
    have ceiling : b - first < ((b - first) / heads + 1) * heads :=
      (Nat.div_lt_iff_lt_mul pos).mp (by omega)
    rw [← rank, Nat.add_mul, Nat.one_mul, Nat.mul_comm ((a - first) / heads) heads] at ceiling
    omega
  rcases Nat.lt_trichotomy x y with h | rfl | h
  · exact False.elim (impossible x y lower lower' h same.symm rank)
  · rfl
  · exact False.elim (impossible y x lower' lower h same rank.symm)

/-- The segment endpoints cover all retained members of one bucket.
The distinct-rows bound is independent of the ID span. -/
theorem segment (keys rows : List Nat) (salt first last bits target : Nat)
    (depth : bits ≤ 32) (unique : keys.Nodup) (physical : keys ⊆ rows)
    (inside : ∀ x ∈ rows, first ≤ x ∧ x ≤ last)
    (bucket : ∀ x ∈ keys, Captured.headBucketKey salt x (2^bits) = target) :
    keys.length ≤ Captured.headBucketSegment (last - first + 1) rows.length (2^bits) := by
  apply Nat.le_min.mpr
  refine ⟨rank_count keys (fun x => (x - first) / (2^bits)) _ unique ?_ ?_,
    unique.length_le_of_subset physical⟩
  · intro x hx
    obtain ⟨lower, upper⟩ := inside x (physical hx)
    have pos : 0 < (2:Nat)^bits := Nat.pow_pos (by decide)
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    let n := last - first + 1 + 2^bits - 1
    have remainder := Nat.mod_lt n pos
    have whole := Nat.div_add_mod n (2^bits)
    rw [Nat.mul_comm] at whole
    change x - first < (n / 2^bits) * 2^bits
    omega
  · intro x hx y hy sameRank
    have same := low_bits salt x y bits depth ((bucket x hx).trans (bucket y hy).symm)
    exact rank_injective first (2^bits) x y (Nat.pow_pos (by decide))
      (inside x (physical hx)).1 (inside y (physical hy)).1 same sameRank

private def lex (a b : Nat × Nat × Nat × Nat) : Prop :=
  a.1 < b.1 ∨ a.1 = b.1 ∧
    (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧
      (a.2.2.1 < b.2.2.1 ∨ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 ≤ b.2.2.2))

theorem ordered_object (subjectBound : Bool) (g s p o g' s' p' o' : Nat)
    (predicate : p = p') (subject : subjectBound = true → s = s')
    (ordered : lex (Captured.headBucketPackKey subjectBound g s p o)
      (Captured.headBucketPackKey subjectBound g' s' p' o')) : o ≤ o' := by
  cases subjectBound <;> simp [lex, Captured.headBucketPackKey] at * <;> omega

theorem endpoints (atIndex : Nat → Nat) (start length index : Nat)
    (ordered : ∀ i j, start ≤ i → i ≤ j → j < start + length → atIndex i ≤ atIndex j)
    (lower : start ≤ index) (upper : index < start + length) :
    atIndex start ≤ atIndex index ∧ atIndex index ≤ atIndex (start + length - 1) := by
  exact ⟨ordered start index (by omega) lower upper,
    ordered index (start + length - 1) lower (by omega) (by omega)⟩

theorem covers_split (start length index : Nat) :
    (start ≤ index ∧ index < start + length) ↔
      (start ≤ index ∧ index < start + Captured.headBucketHalf length) ∨
      (start + Captured.headBucketHalf length ≤ index ∧
        index < start + Captured.headBucketHalf length + (length - Captured.headBucketHalf length)) := by
  unfold Captured.headBucketHalf
  omega

/-- Each chosen interval or fixed head contributes an independent cap.
Assign each retained head to one of the sets covering its binding. -/
theorem combine (keys : List Nat) (left right : Nat → Bool) (a b : Nat)
    (covered : ∀ x ∈ keys, left x = true ∨ right x = true)
    (leftBound : (keys.filter left).length ≤ a)
    (rightBound : (keys.filter right).length ≤ b) :
    keys.length ≤ a + b := by
  have incl (xs : List Nat) (cover : ∀ x ∈ xs, left x = true ∨ right x = true) :
      xs.length ≤ (xs.filter left).length + (xs.filter right).length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have here := cover x (List.mem_cons_self ..)
      have rest := ih (fun y hy => cover y (List.mem_cons_of_mem _ hy))
      simp only [List.filter_cons, List.length_cons]
      rcases here with h | h <;> simp [h] <;> split <;> simp_all <;> omega
  have total := incl keys covered
  omega

private theorem visit_cap (visits : List Nat) (capacity before cap : Nat)
    (prior : boundedHeadVisits capacity before visits)
    (bounded : ∀ visit ∈ visits, visit ≤ cap) :
    boundedHeadVisits (min capacity cap) before visits := by
  induction visits generalizing before with
  | nil => trivial
  | cons value rest ih =>
    obtain ⟨price, tail⟩ := prior
    refine ⟨?_, ih (before + 1) tail (fun v hv =>
      bounded v (List.mem_cons_of_mem _ hv))⟩
    have here := bounded value (List.mem_cons_self ..)
    omega

theorem tightened (visits : List Nat) (attempts capacity words heads rows cap : Nat)
    (eligible : 2 ≤ heads) (spills : heads < words)
    (room : Captured.headBitmapCutoff words heads ≤ capacity)
    (reachable : Captured.headBitmapCutoff words heads < attempts)
    (prior : boundedHeadVisits (Captured.headBitmapCutoff words heads) 0 visits)
    (limited : ∀ visit ∈ visits, visit ≤ cap)
    (count : visits.length ≤ attempts) (fits : rows ≤ capacity) :
    visits.sum + Captured.headBitmapCharge words rows ≤
      Captured.headBucketTight attempts capacity words heads cap := by
  apply Nat.le_min.mpr
  have visit := Forecast.head_visit_trace visits attempts _
    (visit_cap visits _ 0 cap prior limited) count
  refine ⟨HeadBitmap.attempted_upper visits attempts capacity words heads rows
    eligible spills room reachable prior count fits, ?_⟩
  unfold Captured.headBitmapCharge
  omega

theorem unpaid_capped (visits : List Nat) (attempts capacity words heads rows cap other paid limit work : Nat)
    (eligible : 2 ≤ heads) (spills : heads < words)
    (room : Captured.headBitmapCutoff words heads ≤ capacity)
    (reachable : Captured.headBitmapCutoff words heads < attempts)
    (prior : boundedHeadVisits (Captured.headBitmapCutoff words heads) 0 visits)
    (limited : ∀ visit ∈ visits, visit ≤ cap)
    (count : visits.length ≤ attempts) (fits : rows ≤ capacity)
    (paidFits : paid ≤ other + visits.sum) (denied : limit < paid + Captured.headBitmapCharge words rows)
    (metered : work ≤ limit) :
    work ≤ other + Captured.headBucketTight attempts capacity words heads cap := by
  have upper := tightened visits attempts capacity words heads rows cap eligible spills room
    reachable prior limited count fits
  omega

theorem counterheadbucket : Captured.headBucketSegment 33 2 32 = 2 := by decide

end Cost.HeadBucket
