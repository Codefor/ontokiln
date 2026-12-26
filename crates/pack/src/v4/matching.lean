import Std
import crates.pack.src.v4.matching_bounds.OrderSpec

/-!
An algorithm-level model of `PackV4::matching` and `Matches::next`.
This file does not link Lean's semantics to the production Rust MIR.
-/

namespace PackMatching

section Partition

variable {α : Type}

/-- Model Rust 1.95's `slice::partition_point` base/size loop on a nonempty
    slice. The fuel is a proof device, not a bound on input size. -/
def partitionLoop (keep : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, base, _ => base
  | fuel + 1, base, size =>
    if 1 < size then
      let half := size / 2
      let mid := base + half
      partitionLoop keep fuel (if keep mid then mid else base) (size - half)
    else
      base + if keep base then 1 else 0

def partitionPoint (rows : List α) (keep : α → Bool) : Nat :=
  if rows.isEmpty then 0 else
    partitionLoop (fun i => (rows[i]?).any keep) rows.length 0 rows.length

private theorem partitionLoop_correct {keep : Nat → Bool} {n cut : Nat}
    (partitioned : ∀ i, i < n → keep i = decide (i < cut))
    (fuel base size : Nat) (positive : 0 < size) (enough : size ≤ fuel)
    (valid : base + size ≤ n) (lower : base ≤ cut) (upper : cut ≤ base + size) :
    partitionLoop keep fuel base size = cut := by
  induction fuel generalizing base size with
  | zero => omega
  | succ fuel ih =>
    by_cases more : 1 < size
    · have midValid : base + size / 2 < n := by omega
      simp only [partitionLoop, ite_eq_left more, partitioned _ midValid]
      by_cases midBefore : base + size / 2 < cut
      · simp only [midBefore, decide_true, ite_true]
        exact ih _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
      · simp only [midBefore, decide_false, Bool.false_eq_true, ite_false]
        exact ih _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · have baseValid : base < n := by omega
      simp only [partitionLoop, ite_eq_right more, partitioned _ baseValid]
      by_cases baseBefore : base < cut <;> simp [baseBefore] <;> omega

theorem keeps_iff_before {rank : α → Nat} {keep : α → Bool}
    (down : ∀ a b, rank a ≤ rank b → keep b = true → keep a = true)
    {rows : List α} (sorted : rows.Pairwise (fun a b => rank a ≤ rank b)) :
    ∀ i (hi : i < rows.length),
      keep rows[i] = decide (i < (rows.takeWhile keep).length) := by
  induction rows with
  | nil => simp
  | cons head tail ih =>
    intro i hi
    cases hk : keep head with
    | false =>
      have noneTail : ∀ a ∈ tail, keep a = false := by
        intro a ha
        cases hva : keep a with
        | false => rfl
        | true =>
          have := down head a (List.rel_of_pairwise_cons sorted ha) hva
          simp [hk] at this
      cases i with
      | zero => simp [hk]
      | succ i =>
        have hi' : i < tail.length := by simpa using hi
        have hm : tail[i] ∈ tail := List.getElem_mem hi'
        simp [hk, noneTail _ hm]
    | true =>
      cases i with
      | zero => simp [hk]
      | succ i =>
        have hi' : i < tail.length := by simpa using hi
        simpa [hk, List.takeWhile_cons] using ih sorted.of_cons i hi'

theorem partitionPoint_correct {rank : α → Nat} {keep : α → Bool}
    (down : ∀ a b, rank a ≤ rank b → keep b = true → keep a = true)
    {rows : List α} (sorted : rows.Pairwise (fun a b => rank a ≤ rank b)) :
    partitionPoint rows keep = (rows.takeWhile keep).length := by
  cases rows with
  | nil => rfl
  | cons a rows =>
    let xs := a :: rows
    let k := (xs.takeWhile keep).length
    have cutBound : k ≤ xs.length := (List.takeWhile_sublist keep).length_le
    have atPos : ∀ i, i < xs.length → (xs[i]?).any keep = decide (i < k) := by
      intro i hi
      simpa [List.getElem?_eq_getElem hi, k] using keeps_iff_before down sorted i hi
    exact partitionLoop_correct atPos xs.length 0 xs.length (by simp [xs])
      (by omega) (by omega) (by omega) (by omega)

end Partition

abbrev Word := Fin 4294967296
def maxWord : Word := ⟨4294967295, by decide⟩

structure Quad where
  graph : Word
  subject : Word
  predicate : Word
  object : Word
  deriving BEq, DecidableEq

structure Row where
  id : Nat
  quad : Quad
  asserted : Bool
  deriving BEq, DecidableEq

inductive View where
  | asserted | inferred | closure
  deriving BEq, DecidableEq

inductive Order where
  | spo | pos | osp
  deriving BEq, DecidableEq

structure Query where
  subject : Option Word := none
  predicate : Option Word := none
  object : Option Word := none
  graph : Option Word := none
  view : View := .closure

def selectOrder (query : Query) : Order :=
  if query.predicate.isSome then
    if query.subject.isSome then .spo else .pos
  else if query.object.isSome then .osp else .spo

structure Key where
  a : Word
  b : Word
  c : Word
  g : Word

def key (order : Order) (row : Row) : Key :=
  let q := row.quad
  match order with
  | .spo => ⟨q.subject, q.predicate, q.object, q.graph⟩
  | .pos => ⟨q.predicate, q.object, q.subject, q.graph⟩
  | .osp => ⟨q.object, q.subject, q.predicate, q.graph⟩

/-- Encode the four fixed-width unsigned digits as a natural number. -/
def rankKey (k : Key) : Nat :=
  PackKeyOrder.rank k.a.val k.b.val k.c.val k.g.val

def lexLess (a b : Key) : Prop :=
  a.a.val < b.a.val ∨ a.a.val = b.a.val ∧ (
    a.b.val < b.b.val ∨ a.b.val = b.b.val ∧ (
      a.c.val < b.c.val ∨ a.c.val = b.c.val ∧ a.g.val < b.g.val))

theorem rankKey_lt_iff_lexLess (a b : Key) : rankKey a < rankKey b ↔ lexLess a b := by
  have haB := a.b.isLt
  have haC := a.c.isLt
  have haG := a.g.isLt
  have hbB := b.b.isLt
  have hbC := b.c.isLt
  have hbG := b.g.isLt
  simp only [rankKey, PackKeyOrder.rank, lexLess, Nat.add_mul]
  omega

/-- The model's numeric sort key and the shared lexicographic upper bound agree. -/
theorem rankKey_le_iff_atMost (k h : Key) :
    rankKey k ≤ rankKey h ↔
      PackKeyOrder.atMost k.a.val k.b.val k.c.val k.g.val
        h.a.val h.b.val h.c.val h.g.val = true := by
  have kb := k.b.isLt
  have kc := k.c.isLt
  have kg := k.g.isLt
  have hb := h.b.isLt
  have hc := h.c.isLt
  have hg := h.g.isLt
  simp only [rankKey, PackKeyOrder.rank, PackKeyOrder.atMost, PackKeyOrder.graphAtMost,
    Nat.add_mul, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

def rowRank (order : Order) (row : Row) : Nat := rankKey (key order row)

def bounds (order : Order) (q : Query) : Option Word × Option Word × Option Word :=
  match order with
  | .spo => (q.subject, q.predicate, q.object)
  | .pos => (q.predicate, q.object, q.subject)
  | .osp => (q.object, q.subject, q.predicate)

def lowKey (order : Order) (q : Query) : Key :=
  let (a, b, c) := bounds order q
  ⟨a.getD 0, b.getD 0, c.getD 0, 0⟩

def highKey (order : Order) (q : Query) : Key :=
  let (a, b, c) := bounds order q
  ⟨a.getD maxWord, b.getD maxWord, c.getD maxWord, maxWord⟩

def permits (expected : Option Word) (actual : Word) : Bool :=
  match expected with
  | none => true
  | some value => value == actual

def visible (view : View) (asserted : Bool) : Bool :=
  match view with
  | .asserted => asserted
  | .inferred => !asserted
  | .closure => true

def matchesRow (q : Query) (row : Row) : Bool :=
  permits q.subject row.quad.subject && permits q.predicate row.quad.predicate &&
    permits q.object row.quad.object && permits q.graph row.quad.graph &&
    visible q.view row.asserted

private theorem maxWord_bound (v : Word) : v.val ≤ maxWord.val := by
  have hv := v.isLt
  change v.val ≤ 4294967295
  omega

private theorem allows_bounds {expected : Option Word} {actual : Word}
    (allows : permits expected actual = true) :
    (expected.getD 0).val ≤ actual.val ∧ actual.val ≤ (expected.getD maxWord).val := by
  cases expected with
  | none => exact ⟨Nat.zero_le _, maxWord_bound _⟩
  | some wanted =>
    have eq : wanted = actual := by simpa [permits] using allows
    subst wanted
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩

private theorem low_le_high_field (o : Option Word) :
    (o.getD 0).val ≤ (o.getD maxWord).val := by
  cases o with
  | none => exact Nat.zero_le _
  | some _ => exact Nat.le_refl _

private theorem rankKey_mono {a b : Key}
    (ha : a.a.val ≤ b.a.val) (hb : a.b.val ≤ b.b.val)
    (hc : a.c.val ≤ b.c.val) (hg : a.g.val ≤ b.g.val) : rankKey a ≤ rankKey b := by
  simp only [rankKey, PackKeyOrder.rank, Nat.add_mul]
  omega

private theorem low_le_high (order : Order) (q : Query) :
    rankKey (lowKey order q) ≤ rankKey (highKey order q) := by
  apply rankKey_mono
  all_goals cases order
  all_goals first | apply low_le_high_field | exact Nat.zero_le _

private theorem match_inside {q : Query} {row : Row} (order : Order)
    (passes : matchesRow q row = true) :
    rankKey (lowKey order q) ≤ rowRank order row ∧
      rowRank order row ≤ rankKey (highKey order q) := by
  simp only [matchesRow, Bool.and_eq_true] at passes
  obtain ⟨⟨⟨⟨s, p⟩, o⟩, _⟩, _⟩ := passes
  have sb := allows_bounds s
  have pb := allows_bounds p
  have ob := allows_bounds o
  have gb := maxWord_bound row.quad.graph
  constructor <;> apply rankKey_mono <;> cases order <;>
    first | exact sb.1 | exact sb.2 | exact pb.1 | exact pb.2 | exact ob.1 | exact ob.2 |
      exact Nat.zero_le _ | exact gb

def Eligible (q : Query) (row : Row) : Prop :=
  (∀ s, q.subject = some s → row.quad.subject = s) ∧
  (∀ p, q.predicate = some p → row.quad.predicate = p) ∧
  (∀ o, q.object = some o → row.quad.object = o) ∧
  (∀ g, q.graph = some g → row.quad.graph = g) ∧
  (q.view = .asserted → row.asserted = true) ∧
  (q.view = .inferred → row.asserted = false)

private theorem permits_spec (expected : Option Word) (actual : Word) :
    permits expected actual = true ↔ ∀ w, expected = some w → actual = w := by
  cases expected with
  | none => simp [permits]
  | some value =>
    simp only [permits, beq_iff_eq, Option.some.injEq]
    constructor
    · intro h w hw
      exact h.symm.trans hw
    · intro h
      exact (h value rfl).symm

private theorem visible_spec (view : View) (asserted : Bool) :
    visible view asserted = true ↔
      (view = .asserted → asserted = true) ∧ (view = .inferred → asserted = false) := by
  cases view <;> cases asserted <;> decide

theorem matchesRow_spec (q : Query) (row : Row) : matchesRow q row = true ↔ Eligible q row := by
  simp only [matchesRow, Bool.and_eq_true, permits_spec, visible_spec, Eligible, and_assoc]

section Range

variable {α : Type}

private theorem filter_window {rows : List α} {keep : α → Bool} {start stop : Nat}
    (ordered : start ≤ stop)
    (before : ∀ i (hi : i < rows.length), i < start → keep rows[i] = false)
    (after : ∀ i (hi : i < rows.length), stop ≤ i → keep rows[i] = false) :
    (((rows.drop start).take (stop - start)).filter keep) = rows.filter keep := by
  have prefixEmpty : (rows.take start).filter keep = [] := by
    refine List.filter_eq_nil_iff.mpr (fun a ha => ?_)
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ha
    have inRows : i < rows.length := Nat.lt_of_lt_of_le hi (List.length_take_le' _ _)
    have beforeStart : i < start := Nat.lt_of_lt_of_le hi (List.length_take_le _ _)
    rw [← heq, List.getElem_take, before _ inRows beforeStart]
    decide
  have suffixEmpty : (((rows.drop start).drop (stop - start)).filter keep) = [] := by
    refine List.filter_eq_nil_iff.mpr (fun a ha => ?_)
    obtain ⟨i, hi, heq⟩ := List.mem_iff_getElem.mp ha
    rw [← heq, List.getElem_drop, List.getElem_drop]
    have inRows : start + (stop - start + i) < rows.length := by
      simp only [List.length_drop] at hi
      omega
    rw [after _ inRows (by omega)]
    decide
  calc
    _ = ((rows.drop start).take (stop - start) ++
        (rows.drop start).drop (stop - start)).filter keep := by
      rw [List.filter_append, suffixEmpty, List.append_nil]
    _ = (rows.drop start).filter keep := by rw [List.take_append_drop]
    _ = (rows.take start ++ rows.drop start).filter keep := by
      rw [List.filter_append, prefixEmpty, List.nil_append]
    _ = _ := by rw [List.take_append_drop]

private theorem partition_range_filter (rank : α → Nat) (keep : α → Bool)
    (rows : List α) (sorted : rows.Pairwise (fun a b => rank a ≤ rank b))
    (low high : Nat) (consistent : low ≤ high)
    (inside : ∀ row, keep row = true → low ≤ rank row ∧ rank row ≤ high) :
    let start := partitionPoint rows (fun row => decide (rank row < low))
    let stop := partitionPoint rows (fun row => decide (rank row ≤ high))
    (((rows.drop start).take (stop - start)).filter keep) = rows.filter keep := by
  let small := fun a => decide (rank a < low)
  let upto := fun a => decide (rank a ≤ high)
  have smallDown : ∀ a b, rank a ≤ rank b → small b = true → small a = true := by
    intro a b h hb
    simp only [small, decide_eq_true_eq] at *
    omega
  have uptoDown : ∀ a b, rank a ≤ rank b → upto b = true → upto a = true := by
    intro a b h hb
    simp only [upto, decide_eq_true_eq] at *
    omega
  dsimp only
  change (((rows.drop (partitionPoint rows small)).take
    (partitionPoint rows upto - partitionPoint rows small)).filter keep) = rows.filter keep
  rw [partitionPoint_correct smallDown sorted, partitionPoint_correct uptoDown sorted]
  apply filter_window
  · apply Nat.le_of_not_gt
    intro h
    have bound : (rows.takeWhile small).length ≤ rows.length :=
      (List.takeWhile_sublist small).length_le
    let i := (rows.takeWhile upto).length
    have hi : i < rows.length := by dsimp [i]; omega
    have isSmall : small rows[i] = true := by
      rw [keeps_iff_before smallDown sorted i hi]
      simp [i, h]
    have notUpto : upto rows[i] = false := by
      rw [keeps_iff_before uptoDown sorted i hi]
      simp [i]
    simp only [small, upto, decide_eq_true_eq, decide_eq_false_iff_not] at isSmall notUpto
    omega
  · intro i hi before
    have h := keeps_iff_before smallDown sorted i hi
    have hlt : rank rows[i] < low := by simpa [small, before] using h
    cases hk : keep rows[i] with
    | false => rfl
    | true => have := (inside _ hk).1; omega
  · intro i hi after
    have h := keeps_iff_before uptoDown sorted i hi
    have hgt : high < rank rows[i] := by
      have notBefore : ¬ i < (rows.takeWhile upto).length := by omega
      simpa [upto, notBefore] using h
    cases hk : keep rows[i] with
    | false => rfl
    | true => have := (inside _ hk).2; omega

/-- Unlike filtered iteration, a physical window also counts rows that
may be rejected by its caller. Its members are exactly the ranked interval. -/
private theorem partition_range_exact (rank : α → Nat) (rows : List α)
    (sorted : rows.Pairwise (fun a b => rank a ≤ rank b)) (low high : Nat)
    (consistent : low ≤ high) :
    let start := partitionPoint rows (fun a => decide (rank a < low))
    let stop := partitionPoint rows (fun a => decide (rank a ≤ high))
    ((rows.drop start).take (stop - start)) =
      rows.filter (fun a => decide (low ≤ rank a ∧ rank a ≤ high)) := by
  let small := fun a => decide (rank a < low)
  let upto := fun a => decide (rank a ≤ high)
  let inside := fun a => decide (low ≤ rank a ∧ rank a ≤ high)
  let start := partitionPoint rows small
  let stop := partitionPoint rows upto
  change ((rows.drop start).take (stop - start)) = rows.filter inside
  have filter := partition_range_filter rank inside rows sorted low high consistent
    (fun a h => of_decide_eq_true h)
  have smallDown : ∀ a b, rank a ≤ rank b → small b = true → small a = true := by
    intro a b h hb
    simp only [small, decide_eq_true_eq] at *
    omega
  have uptoDown : ∀ a b, rank a ≤ rank b → upto b = true → upto a = true := by
    intro a b h hb
    simp only [upto, decide_eq_true_eq] at *
    omega
  have hs : start = (rows.takeWhile small).length := partitionPoint_correct smallDown sorted
  have ht : stop = (rows.takeWhile upto).length := partitionPoint_correct uptoDown sorted
  have all : ∀ a ∈ (rows.drop start).take (stop - start), inside a = true := by
    intro a member
    obtain ⟨i, h, eq⟩ := List.mem_iff_getElem.mp member
    have len := List.length_take_le' (stop - start) (rows.drop start)
    have hi : start + i < rows.length := by
      simp only [List.length_drop] at len
      omega
    have within : start + i < stop := by
      have upper := List.length_take_le (stop - start) (rows.drop start)
      omega
    rw [← eq, List.getElem_take, List.getElem_drop]
    have hl := keeps_iff_before smallDown sorted (start + i) hi
    have hu := keeps_iff_before uptoDown sorted (start + i) hi
    rw [← hs] at hl
    rw [← ht] at hu
    simp only [small, upto, inside] at *
    simp_all <;> omega
  rw [← List.filter_eq_self.mpr all]
  exact filter

end Range

section Cursor

variable {α : Type}

/-- `Matches::next` on the remaining resolved rows of the candidate range. -/
def step (keep : α → Bool) : List α → Option (α × List α)
  | [] => none
  | row :: tail => if keep row then some (row, tail) else step keep tail

theorem step_spec (keep : α → Bool) (rows : List α) :
    match step keep rows with
    | none => rows.filter keep = []
    | some (row, rest) => rest.length < rows.length ∧ rows.filter keep = row :: rest.filter keep := by
  induction rows with
  | nil => rfl
  | cons head tail ih =>
    cases h : keep head with
    | true => simp [step, h]
    | false =>
      cases ht : step keep tail with
      | none => simpa [step, h, ht] using ih
      | some pair =>
        rcases pair with ⟨a, rest⟩
        rw [ht] at ih
        simp only [step, h, Bool.false_eq_true, ite_false, ht, List.length_cons, List.filter_cons]
        exact ⟨by omega, ih.2⟩

def collect (keep : α → Bool) : Nat → List α → List α
  | 0, _ => []
  | fuel + 1, rows =>
    match step keep rows with
    | none => []
    | some (row, rest) => row :: collect keep fuel rest

theorem collect_eq_filter (keep : α → Bool) (fuel : Nat) (rows : List α)
    (enough : rows.length ≤ fuel) : collect keep fuel rows = rows.filter keep := by
  induction fuel generalizing rows with
  | zero =>
    have h : rows = [] := List.length_eq_zero_iff.mp (by omega)
    simp [collect, h]
  | succ fuel ih =>
    have spec := step_spec keep rows
    cases h : step keep rows with
    | none =>
      rw [h] at spec
      simpa [collect, h] using spec.symm
    | some pair =>
      rcases pair with ⟨row, rest⟩
      rw [h] at spec
      simp only [collect, h]
      have smaller := spec.1
      rw [ih _ (by omega), spec.2]

/-- A finite iterator trace ending with `None`, not a truncated collection. -/
inductive Exhausts (keep : α → Bool) : List α → List α → Prop where
  | done {rows} : step keep rows = none → Exhausts keep rows []
  | yield {rows row rest output} : step keep rows = some (row, rest) →
      Exhausts keep rest output → Exhausts keep rows (row :: output)

theorem collect_exhausts (keep : α → Bool) (fuel : Nat) (rows : List α)
    (enough : rows.length < fuel) : Exhausts keep rows (collect keep fuel rows) := by
  induction fuel generalizing rows with
  | zero => omega
  | succ fuel ih =>
    have spec := step_spec keep rows
    cases h : step keep rows with
    | none => simpa only [collect, h] using Exhausts.done h
    | some pair =>
      rcases pair with ⟨row, rest⟩
      rw [h] at spec
      have smaller := spec.1
      simpa only [collect, h] using Exhausts.yield h (ih rest (by omega))

end Cursor

/-- The index permutation after resolving its row IDs against the Pack. -/
structure Pack where
  physical : List Row
  index : Order → List Row

def Pack.Valid (pack : Pack) : Prop :=
  (pack.physical.map Row.id).Nodup ∧
  ∀ order,
    (pack.index order).Perm pack.physical ∧
    (pack.index order).Pairwise (fun a b => rowRank order a ≤ rowRank order b)

def candidates (q : Query) (pack : Pack) : List Row :=
  let order := selectOrder q
  let idx := pack.index order
  if (bounds order q).1.isNone then idx else
    let start := partitionPoint idx (fun row => decide (rowRank order row < rankKey (lowKey order q)))
    let stop := partitionPoint idx (fun row => decide (rowRank order row ≤ rankKey (highKey order q)))
    (idx.drop start).take (stop - start)

/-- Collect all results through the next-step model, including a final `None`. -/
def matchingAll (q : Query) (pack : Pack) : List Row :=
  let remaining := candidates q pack
  collect (matchesRow q) (remaining.length + 1) remaining

def fullScan (q : Query) (pack : Pack) : List Row := pack.physical.filter (matchesRow q)

theorem matchingAll_exhausts (q : Query) (pack : Pack) :
    Exhausts (matchesRow q) (candidates q pack) (matchingAll q pack) :=
  collect_exhausts _ _ _ (Nat.lt_succ_self _)

theorem matchingAll_eq_index_scan (q : Query) (pack : Pack) (valid : pack.Valid) :
    matchingAll q pack = (pack.index (selectOrder q)).filter (matchesRow q) := by
  unfold matchingAll
  rw [collect_eq_filter _ _ _ (by omega)]
  unfold candidates
  dsimp only
  split
  · rfl
  · exact partition_range_filter _ _ _ (valid.2 _).2 _ _ (low_le_high _ _) fun _ h =>
      match_inside (selectOrder q) h

/-- Full algorithm specification for every finite valid Pack and every query.
    Permutation equivalence preserves multiplicity but not canonical row order. -/
theorem matchingAll_perm_fullScan (q : Query) (pack : Pack) (valid : pack.Valid) :
    (matchingAll q pack).Perm (fullScan q pack) := by
  rw [matchingAll_eq_index_scan q pack valid, fullScan]
  exact (valid.2 _).1.filter _

theorem matchingAll_iff_eligible (q : Query) (pack : Pack) (valid : pack.Valid) (r : Row) :
    r ∈ matchingAll q pack ↔ r ∈ pack.physical ∧ Eligible q r := by
  rw [(matchingAll_perm_fullScan q pack valid).mem_iff, fullScan, List.mem_filter, matchesRow_spec]

theorem matchingAll_no_duplicate_ids (q : Query) (pack : Pack) (valid : pack.Valid) :
    ((matchingAll q pack).map Row.id).Nodup := by
  have hsub : List.Sublist (fullScan q pack) pack.physical := List.filter_sublist
  have hNoDup : ((fullScan q pack).map Row.id).Nodup := (hsub.map _).nodup valid.1
  exact (((matchingAll_perm_fullScan q pack valid).map Row.id).nodup_iff).mpr hNoDup

private def spoQuery (s p o : Option Word) : Query :=
  { subject := s, predicate := p, object := o }

private theorem ground_interval (s p o : Word) (row : Row) :
    let q := spoQuery (some s) (some p) (some o)
    rankKey (lowKey .spo q) ≤ rowRank .spo row ∧ rowRank .spo row ≤ rankKey (highKey .spo q) ↔
      matchesRow q row = true := by
  dsimp only
  constructor
  · intro inside
    have hs := row.quad.subject.isLt
    have hp := row.quad.predicate.isLt
    have ho := row.quad.object.isLt
    have hg := row.quad.graph.isLt
    have sb := s.isLt
    have pb := p.isLt
    have ob := o.isLt
    simp only [rowRank, rankKey, key, lowKey, highKey, bounds, spoQuery, Option.getD,
      PackKeyOrder.rank, maxWord, Nat.add_mul] at inside
    have sb' : row.quad.subject = s := Fin.ext (by omega)
    have pb' : row.quad.predicate = p := Fin.ext (by omega)
    have ob' : row.quad.object = o := Fin.ext (by omega)
    simp [matchesRow, spoQuery, permits, visible, sb', pb', ob']
  · exact match_inside .spo

private theorem ground_candidate_count (pack : Pack) (valid : pack.Valid) (s p o : Word) :
    (candidates (spoQuery (some s) (some p) (some o)) pack).length =
      (fullScan (spoQuery (some s) (some p) (some o)) pack).length := by
  let q := spoQuery (some s) (some p) (some o)
  have order : selectOrder q = .spo := rfl
  have lead : (bounds .spo q).1.isNone = false := rfl
  change (candidates q pack).length = (fullScan q pack).length
  unfold candidates
  simp only [order, lead, Bool.false_eq_true, ite_false]
  rw [partition_range_exact _ _ (valid.2 .spo).2 _ _ (low_le_high .spo q)]
  have same : (fun row => decide
      (rankKey (lowKey .spo q) ≤ rowRank .spo row ∧
        rowRank .spo row ≤ rankKey (highKey .spo q))) = matchesRow q := by
    funext row
    exact Bool.eq_iff_iff.mpr (by simpa using ground_interval s p o row)
  rw [same]
  exact ((valid.2 .spo).1.filter _).length_eq

private theorem length_filter_inclusion {α : Type} (rows : List α) (f g : α → Bool)
    (subset : ∀ row, f row = true → g row = true) :
    (rows.filter f).length ≤ (rows.filter g).length := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    cases h : f row with
    | false => cases k : g row <;> simp [h, k] <;> omega
    | true => simp [h, subset row h, ih]

/-- Full SPO selects exactly its physical triples; forgetting bindings can
only widen the charged interval, even when it selects a different index. -/
theorem ground_candidate_ceiling (pack : Pack) (valid : pack.Valid)
    (s p o : Option Word) (subject predicate object : Word)
    (hs : permits s subject = true) (hp : permits p predicate = true)
    (ho : permits o object = true) :
    (candidates (spoQuery (some subject) (some predicate) (some object)) pack).length ≤
      (candidates (spoQuery s p o) pack).length := by
  rw [ground_candidate_count pack valid]
  let q := spoQuery s p o
  have bound := (matchingAll_perm_fullScan q pack valid).length_eq
  unfold matchingAll at bound
  rw [collect_eq_filter _ _ _ (by omega)] at bound
  apply Nat.le_trans _ (Nat.le_trans (Nat.le_of_eq bound.symm) (List.length_filter_le _ _))
  apply length_filter_inclusion
  intro row actual
  simp [matchesRow, spoQuery, permits, visible] at actual
  obtain ⟨⟨subj, pred⟩, obj⟩ := actual
  have graph : permits none row.quad.graph = true := rfl
  change matchesRow (spoQuery s p o) row = true
  simp [matchesRow, spoQuery, visible, ← subj, ← pred, ← obj, hs, hp, ho, graph]

section Examples

private def boundaryPack : Pack :=
  let named : Row := ⟨0, ⟨7, 0, 2, 1⟩, true⟩
  let default : Row := ⟨1, ⟨maxWord, 0, 2, 1⟩, false⟩
  { physical := [named, default], index := fun _ => [named, default] }

private def boundaryQuery : Query :=
  { subject := some 0, predicate := some 2, object := some 1, graph := some maxWord }

-- At the upper bound, the physical default graph row is still included.
#guard (matchingAll boundaryQuery boundaryPack).map Row.id == [1]
#guard (matchingAll { boundaryQuery with graph := none } boundaryPack).map Row.id == [0, 1]
#guard (matchingAll { boundaryQuery with view := .asserted } boundaryPack).isEmpty
#guard (matchingAll { boundaryQuery with view := .inferred } boundaryPack).map Row.id == [1]
#guard (matchingAll {} { physical := [], index := fun _ => [] }).isEmpty

end Examples

end PackMatching
