import DecisionRust
import src.engine.Cost
import crates.pack.src.v4.matching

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

/-- Paying for each adjacent slab slice charges at most its retained
rows. The sequence may stop early, including on a rejected append. -/
theorem frontier_partition (ends : List Nat) (start capacity : Nat)
    (appendOnly : boundedFrontierEnds capacity start ends) :
    start + (frontierWidths start ends).sum ≤ capacity := by
  induction ends generalizing start with
  | nil => simpa [frontierWidths, boundedFrontierEnds] using appendOnly
  | cons stop rest ih =>
    rcases appendOnly with ⟨ordered, tailBound⟩
    have cost := ih stop tailBound
    simp only [frontierWidths, List.sum_cons]
    omega

/-- Every later traversal is driven by a nonempty frontier. Termination
or refusal can omit the tail of the stream, without increasing this count. -/
theorem pivot_rounds (frontiers : List Nat) (capacity : Nat)
    (fits : frontiers.sum ≤ capacity) : pivotRounds frontiers ≤ capacity := by
  suffices count : pivotRounds frontiers ≤ frontiers.sum by omega
  clear fits capacity
  induction frontiers with
  | nil => decide
  | cons rows later ih =>
    cases rows <;> simp [pivotRounds, List.sum_cons] at ih ⊢ <;> omega

private theorem frontierScale (frontiers : List Nat) (parents : Nat) :
    perPivot parents frontiers = Captured.repeatCost frontiers.sum parents := by
  induction frontiers with
  | nil => simp [perPivot, Captured.repeatCost]
  | cons rows later ih =>
    simpa [perPivot, Captured.repeatCost, Nat.add_mul] using
      congrArg (fun work => rows * parents + work) ih

/-- The selected pivot is visited once per candidate and per incoming
binding. A checked product with the slab capacity bounds all later rounds. -/
theorem pivot_work (frontiers : List Nat) (parents capacity : Nat)
    (fits : frontiers.sum ≤ capacity) :
    perPivot parents frontiers ≤ Captured.repeatCost capacity parents := by
  rw [frontierScale]
  exact Nat.mul_le_mul_right parents fits

/-- A suffix spends at most a fixed amount for each successful pivot
binding. This upper bound also permits every visited candidate to bind. -/
theorem pivot_suffix (frontiers : List Nat) (parents capacity work : Nat)
    (fits : frontiers.sum ≤ capacity) :
    Captured.repeatCost (perPivot parents frontiers) work ≤
      Captured.repeatCost (Captured.repeatCost capacity parents) work :=
  Nat.mul_le_mul_right work (pivot_work frontiers parents capacity fits)

theorem counterfrontierprefix :
    Captured.repeatPrefix 0 2 = true ∧ Captured.repeatPrefix 2 0 = false := by decide

theorem pivot_prefix (frontiers : List Nat) (level pivot capacity : Nat)
    (fits : frontiers.sum ≤ capacity) (before : level < pivot) :
    (if Captured.repeatPrefix level pivot then pivotRounds frontiers else 1) ≤ capacity := by
  simpa [Captured.repeatPrefix, before] using pivot_rounds frontiers capacity fits

theorem counterpivotslot :
    Captured.usePivotKey [3, 3] [3] = true ∧ Captured.usePivotKey [3, 4] [3] = false := by decide

theorem counterheadmin :
    Captured.headMinimum none = 0 ∧ Captured.headMinimum (some 99) = 99 := by decide

theorem pivot_slot (variables keys : List Nat) :
    Captured.usePivotKey variables keys = sharedPivotKey variables keys := by
  cases variables with
  | nil => rfl
  | cons slot rest =>
    apply Bool.eq_iff_iff.mpr
    simp only [Captured.usePivotKey, sharedPivotKey, Captured.pivotSlotMatches,
      Bool.and_eq_true, List.all_eq_true, List.any_eq_true, List.contains_iff_mem,
      beq_iff_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨same, key, present, rfl⟩
      exact ⟨fun x hx => (same x hx).symm, present⟩
    · rintro ⟨same, present⟩
      exact ⟨fun x hx => (same x hx).symm, slot, present, rfl⟩

/-- All columns are either fixed by the rule or supplied by this one key.
Equal keys for two distinct frontier rows are therefore impossible. -/
theorem pivot_key_unique (fixed : List (Option Nat)) (first second : List Nat)
    (left right : Nat) (l : first = pivotRow fixed left) (r : second = pivotRow fixed right)
    (distinct : first ≠ second) : left ≠ right := by
  intro same
  exact distinct (l.trans (by rw [same, ← r]))

private theorem atMostOne (keys : List Nat) (row : Nat) (disjoint : keys.Nodup) :
    (keys.filter (· == row)).length ≤ 1 := by
  induction keys with
  | nil => simp
  | cons k rest ih =>
    have h := List.nodup_cons.mp disjoint
    by_cases z : k = row
    · subst row
      have empty : rest.filter (· == k) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        simp only [beq_iff_eq]
        intro equal
        subst x
        exact h.1 hx
      simp [empty]
    · simpa [List.filter_cons, z] using ih h.2

/-- Physical rows may repeat in the projection, as when the same key
occurs in several graphs. Each occurrence is charged at most once. -/
theorem pivot_lookup (keys rows : List Nat) (disjoint : keys.Nodup) :
    keyedVisits keys rows ≤ rows.length := by
  induction rows with
  | nil => simp [keyedVisits]
  | cons row rest ih =>
    simp only [keyedVisits, List.map_cons, List.sum_cons, List.length_cons] at *
    have one := atMostOne keys row disjoint
    omega

theorem pivot_lookup_price (keys rows : List Nat) (depth parents width : Nat)
    (disjoint : keys.Nodup) (count : keys.length ≤ parents) (base : rows.length ≤ width) :
    Captured.batchRead depth keys.length (keyedVisits keys rows) ≤
      Captured.batchRead depth parents width := by
  apply Nat.add_le_add
  · exact Nat.mul_le_mul_right (2 * depth) count
  · exact Nat.le_trans (pivot_lookup keys rows disjoint) base

private theorem triangular_step (n : Nat) :
    n * (n - 1) + 2 * n = (n + 1) * n := by
  cases n with
  | zero => decide
  | succ n =>
    simp only [Nat.succ_sub_one, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega

private theorem head_budget_twice (capacity attempts : Nat) :
    let rising := min attempts capacity
    2 * headVisitBudget capacity attempts =
      rising * (rising - 1) + 2 * ((attempts - rising) * capacity) := by
  induction attempts with
  | zero => simp [headVisitBudget]
  | succ n ih =>
    by_cases filling : n < capacity
    · have old : min n capacity = n := Nat.min_eq_left (by omega)
      have new : min (n + 1) capacity = n + 1 := Nat.min_eq_left (by omega)
      simp only [old, Nat.sub_self, Nat.zero_mul] at ih
      simp only [headVisitBudget, old, new, Nat.sub_self, Nat.zero_mul,
        Nat.add_sub_cancel, Nat.mul_add, ih]
      exact triangular_step n
    · have old : min n capacity = capacity := Nat.min_eq_right (by omega)
      have new : min (n + 1) capacity = capacity := Nat.min_eq_right (by omega)
      have next : n + 1 - capacity = (n - capacity) + 1 := by omega
      simp only [old] at ih
      simp only [headVisitBudget, old, new, next, Nat.add_mul, Nat.one_mul, Nat.mul_add, ih]
      omega

theorem counterheadvisits :
    Captured.headProbeUpper 0 7 = 0 ∧ Captured.headProbeUpper 7 0 = 0 ∧
      Captured.headProbeUpper 3 5 = 3 ∧ Captured.headProbeUpper 5 2 = 7 := by decide

theorem head_visit_price (attempts capacity : Nat) :
    Captured.headProbeUpper attempts capacity = headVisitBudget capacity attempts := by
  have twice := head_budget_twice capacity attempts
  dsimp [Captured.headProbeUpper] at twice ⊢
  omega

private theorem head_budget_mono (capacity a b : Nat) (before : a ≤ b) :
    headVisitBudget capacity a ≤ headVisitBudget capacity b := by
  induction b with
  | zero => simp [show a = 0 by omega]
  | succ b ih =>
    by_cases earlier : a ≤ b
    · have step := ih earlier
      simp only [headVisitBudget]
      omega
    · simp [show a = b + 1 by omega]

private theorem head_visit_prefix (visits : List Nat) (capacity prior : Nat)
    (bounded : boundedHeadVisits capacity prior visits) :
    visits.sum + headVisitBudget capacity prior ≤
      headVisitBudget capacity (prior + visits.length) := by
  induction visits generalizing prior with
  | nil => simp
  | cons cost later ih =>
    obtain ⟨visit, tail⟩ := bounded
    have rest := ih (prior + 1) tail
    rw [show prior + (cost :: later).length = (prior + 1) + later.length by simp; omega]
    simp only [List.sum_cons, headVisitBudget] at *
    omega

/-- Repeated or rejected heads may scan existing rows without retaining
another row. An early stop uses a prefix of the same attempt allowance. -/
theorem head_visit_trace (visits : List Nat) (attempts capacity : Nat)
    (bounded : boundedHeadVisits capacity 0 visits) (count : visits.length ≤ attempts) :
    visits.sum ≤ Captured.headProbeUpper attempts capacity := by
  rw [head_visit_price]
  have cost := head_visit_prefix visits capacity 0 bounded
  simp only [Nat.zero_add, headVisitBudget, Nat.add_zero] at cost
  exact Nat.le_trans cost (head_budget_mono capacity visits.length attempts count)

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

private theorem minimum_le (cell : Option Nat) (value : Nat)
    (fits : fitsCoordinate cell value) : Captured.headMinimum cell ≤ value := by
  cases cell with
  | none => simp [Captured.headMinimum]
  | some fixed =>
    simp [fitsCoordinate] at fits
    simp [Captured.headMinimum, fits]

/-- A ground head in the Pack's domain implies the same test succeeds
with the variables set to zero. The reverse is unnecessary for pricing. -/
theorem head_minimum_domain (terms defaultGraph g s p o : Nat)
    (cg cs cp co : Option Nat)
    (fg : fitsCoordinate cg g) (fs : fitsCoordinate cs s)
    (fp : fitsCoordinate cp p) (fo : fitsCoordinate co o)
    (ground : Captured.probePackHead terms defaultGraph g s p o = true) :
    Captured.probePackHead terms defaultGraph
      (Captured.headMinimum cg) (Captured.headMinimum cs)
      (Captured.headMinimum cp) (Captured.headMinimum co) = true := by
  obtain ⟨hs, hp, ho, hg⟩ := (head_domain terms defaultGraph g s p o).mp ground
  apply (head_domain ..).mpr
  refine ⟨Nat.lt_of_le_of_lt (minimum_le cs s fs) hs,
    Nat.lt_of_le_of_lt (minimum_le cp p fp) hp, Nat.lt_of_le_of_lt (minimum_le co o fo) ho, ?_⟩
  cases cg with
  | none => right; simpa [Captured.headMinimum] using Nat.zero_lt_of_lt hs
  | some fixed =>
    simp [fitsCoordinate] at fg
    simpa [Captured.headMinimum, fg] using hg

theorem head_exclusion (terms defaultGraph g s p o : Nat)
    (visible : List (Nat × Nat × Nat × Nat))
    (valid : ∀ q ∈ visible, packQuad terms defaultGraph q) :
    (if Captured.probePackHead terms defaultGraph g s p o then
      decide ((g, s, p, o) ∈ visible) else false) =
      decide ((g, s, p, o) ∈ visible) := by
  by_cases member : (g, s, p, o) ∈ visible
  · simp [member, (head_domain terms defaultGraph g s p o).mpr (valid _ member)]
  · simp [member]

theorem counterheadlookup :
    Captured.ruleHeadLookup (some (7 : Nat)) (some 3) (some 4) none =
      (none, some 3, some 4, none) := by decide

theorem head_lookup_scope (g s p o : Option Nat) (row : Nat × Nat × Nat × Nat) :
    let (graph, subject, predicate, object) := Captured.ruleHeadLookup g s p o
    (fitsCoordinate graph row.1 ∧ fitsCoordinate subject row.2.1 ∧
      fitsCoordinate predicate row.2.2.1 ∧ fitsCoordinate object row.2.2.2) ↔
    headPackMayRead s p o row := by
  simp [Captured.ruleHeadLookup, headPackMayRead, fitsCoordinate]

theorem head_interval_upper (pack : PackMatching.Pack) (valid : pack.Valid) (probes : Nat)
    (g s p o : Option PackMatching.Word) (subject predicate object : PackMatching.Word)
    (hs : PackMatching.permits s subject = true) (hp : PackMatching.permits p predicate = true)
    (ho : PackMatching.permits o object = true) :
    let (graph, s', p', o') := Captured.ruleHeadLookup g s p o
    let q : PackMatching.Query := { subject := s', predicate := p', object := o', graph }
    let ground : PackMatching.Query := {
      subject := some subject, predicate := some predicate, object := some object }
    Captured.accessCost probes (PackMatching.candidates ground pack).length ≤
      Captured.accessCost probes (PackMatching.candidates q pack).length := by
  exact Nat.add_le_add_left (PackMatching.ground_candidate_ceiling pack valid s p o
    subject predicate object hs hp ho) (2 * probes)

theorem counterfeed :
    Captured.sameFixed 1 1 = true ∧ Captured.sameFixed 1 2 = false := by decide

theorem counterempty :
    Captured.emptyBodyInterval true 0 = true ∧
    Captured.emptyBodyInterval true 1 = false ∧
    Captured.emptyBodyInterval false 0 = false := by decide

def coordinatesCanFeed : Option Nat → Option Nat → Bool
  | some a, some b => Captured.sameFixed a b
  | _, _ => true

theorem coordinate_exact (head body : Option Nat) :
    coordinatesCanFeed head body = true ↔ sharedCoordinate head body := by
  cases head <;> cases body <;> simp [coordinatesCanFeed, Captured.sameFixed, sharedCoordinate, eq_comm]

theorem matching_feed (head body : Fin 4 → Option Nat) (row : Fin 4 → Nat)
    (matches_head : ∀ i, fitsCoordinate (head i) (row i))
    (matches_body : ∀ i, fitsCoordinate (body i) (row i)) :
    ∀ i, coordinatesCanFeed (head i) (body i) = true := by
  intro i
  exact (coordinate_exact ..).mpr ⟨row i, matches_head i, matches_body i⟩

theorem empty_body (rules : Bool) (base bound delta : List Nat)
    (refines : refinedInterval base bound) :
    (if Captured.emptyBodyInterval rules base.length then [] else bound) ++ delta =
      bound ++ delta := by
  split
  · rename_i skipped
    have empty : base = [] := by
      have width : base.length = 0 := by
        simp only [Captured.emptyBodyInterval, Bool.and_eq_true, decide_eq_true_eq] at skipped
        exact skipped.2
      simpa using width
    have bound_empty : bound = [] := by
      cases bound with
      | nil => rfl
      | cons x xs => simpa [empty] using refines x (by simp)
    simp [bound_empty]
  · rfl

/-- The cached key is the maximum of the appended heads in lexicographic
rank order. None is possible only before any row has been published. -/
def Maximum (top : Option Nat) (heads : List Nat) : Prop :=
  (top = none ↔ heads = []) ∧ ∀ key ∈ heads, ∃ limit, top = some limit ∧ key ≤ limit

theorem counterlimit :
    Captured.probeHeadBucket true 5 5 = true ∧
    Captured.probeHeadBucket true 5 6 = false ∧
    Captured.probeHeadBucket false 5 5 = false := by decide

/-- Restrict the proof to the candidates of the selected bucket. Equal
quads hash to the same bucket, and the captured loop compares full keys. -/
theorem bucket_guard (top : Option Nat) (heads bucket : List Nat) (key : Nat)
    (valid : Maximum top heads) (subset : ∀ k ∈ bucket, k ∈ heads) :
    (if Captured.probeHeadBucket top.isSome (top.getD 0) key
     then unseenHead key bucket else true) = unseenHead key bucket := by
  by_cases mem : key ∈ bucket
  · obtain ⟨limit, ht, hle⟩ := valid.2 key (subset key mem)
    simp [ht, hle, Captured.probeHeadBucket]
  · simp [unseenHead, mem]

/-- Update the cached maximum only after appending. A duplicate or a
rejected charge/byte check leaves the old bound valid. -/
theorem bucket_update (top : Option Nat) (heads : List Nat) (key : Nat)
    (valid : Maximum top heads) :
    Maximum
      (if Captured.probeHeadBucket top.isSome (top.getD 0) key then top else some key)
      (key :: heads) := by
  cases top with
  | none =>
    have empty := valid.1.mp rfl
    simp [empty, Maximum, Captured.probeHeadBucket]
  | some limit =>
    by_cases h : key ≤ limit
    · simp [Captured.probeHeadBucket, h, Maximum]
      intro old ho
      obtain ⟨bound, eq, le⟩ := valid.2 old ho
      exact Option.some.inj eq ▸ le
    · simp [Captured.probeHeadBucket, h, Maximum]
      intro old ho
      obtain ⟨bound, eq, le⟩ := valid.2 old ho
      exact Nat.le_trans (Option.some.inj eq ▸ le) (Nat.le_of_lt (Nat.lt_of_not_ge h))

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

private theorem head_budget_rectangle (attempts capacity : Nat) :
    headVisitBudget capacity attempts ≤ attempts * capacity := by
  induction attempts with
  | zero => simp [headVisitBudget]
  | succ attempts ih =>
    simp only [headVisitBudget, Nat.succ_mul]
    exact Nat.add_le_add ih (Nat.min_le_right ..)

theorem head_visit_widened (attempts capacity : Nat)
    (a : attempts < 2^64) (c : capacity < 2^64) :
    min attempts capacity * (min attempts capacity - 1) < 2^128 ∧
      Captured.headProbeUpper attempts capacity < 2^128 := by
  have cap : min attempts capacity ≤ capacity := Nat.min_le_right ..
  have rect := widened attempts capacity a c
  refine ⟨Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.min_le_left ..) (by omega)) rect, ?_⟩
  rw [head_visit_price]
  exact Nat.lt_of_le_of_lt (head_budget_rectangle attempts capacity) rect

end Cost.Forecast
