import DecisionRust
import src.engine.Cost
import crates.compiler.src.v4.source_ids

/-! K10. Complete keys are abstract names, distinct even when their hashes
coincide. The projection checks the two parser-local cells, fallback calls,
invalidation, byte copy and ID publication. Equality of two equal-length
slices is equality of the corresponding IRIs. C3 supplies localId. -/
namespace Cost.Recent

theorem counterwidth : Captured.iriEligible 128 = true := by decide
theorem counterlength : Captured.iriHit 4 3 true = false := by decide
theorem countercontent : Captured.iriHit 3 3 false = false := by decide

theorem eligible_exact (n : Nat) :
    Captured.iriEligible n = shortIri n ∧
    (Captured.iriEligible n → 0 < n ∧ n ≤ 128 ∧ n < 256) := by
  constructor
  · apply Bool.eq_iff_iff.mpr
    simp [Captured.iriEligible, shortIri]
    omega
  · intro h
    simp [Captured.iriEligible] at h
    omega

/-- Prefix equality alone can never justify reuse, even after a shorter
key overwrote only part of a previous buffer. -/
theorem hit_exact (used n : Nat) (same : Bool) :
    Captured.iriHit used n same = true ↔ used = n ∧ same = true := by
  simp [Captured.iriHit]

structure Dict where
  find : Nat → Option Nat
  size : Nat

abbrev Cell := Option (Nat × Nat)
def Valid (d : Dict) (c : Cell) : Prop :=
  ∀ k i, c = some (k, i) → d.find k = some i

def put (d : Dict) (k i : Nat) : Dict :=
  if (d.find k).isSome then d
  else ⟨fun j => if j = k then some i else d.find j, d.size + 1⟩

def slow (d : Dict) (k : Nat) : Option (Nat × Dict) :=
  (SourceIds.localId (d.find k) d.size).map fun i => (i, put d k i)

variable (w : Nat → Nat)

def reuse (c : Cell) (k : Nat) : Option Nat :=
  match c with
  | none => none
  | some (p, i) =>
    if Captured.iriEligible (w k) && Captured.iriHit (w p) (w k) (decide (p = k))
    then some i else none

def remember (c : Cell) (k i : Nat) : Cell :=
  if Captured.iriEligible (w k) then some (k, i) else c

def lookup (d : Dict) (c : Cell) (k : Nat) : Option (Nat × Dict) :=
  match reuse w c k with
  | some i => some (i, d)
  | none => slow d k

theorem lookup_sound (d : Dict) (c : Cell) (k : Nat) (ok : Valid d c) :
    lookup w d c k = slow d k := by
  unfold lookup
  cases c with
  | none => rfl
  | some pair =>
    obtain ⟨p,i⟩ := pair
    by_cases h : p = k
    · subst p
      have found := ok k i rfl
      by_cases keep : Captured.iriEligible (w k) = true <;>
        simp [reuse, hit_exact, slow, SourceIds.localId, found, put, keep]
    · simp [reuse, hit_exact, h]

/-- An intervening graph, object or other lane can add a key but cannot
rebind the old one. The bound also covers an exhausted dictionary. -/
theorem preserve (d d' : Dict) (c : Cell) (k i : Nat) (ok : Valid d c)
    (step : slow d k = some (i, d')) :
    Valid d' c ∧ Valid d' (remember w c k i) := by
  have facts : d'.find k = some i ∧ Valid d' c := by
    cases h : d.find k with
    | some old =>
      simp [slow, SourceIds.localId, h, put] at step
      obtain ⟨rfl,rfl⟩ := step
      exact ⟨h, ok⟩
    | none =>
      by_cases space : d.size < 4294967295
      · simp [slow, SourceIds.localId, h, put, space] at step
        obtain ⟨rfl,rfl⟩ := step
        refine ⟨by simp, ?_⟩
        intro p j hp
        have prior := ok p j hp
        have ne : p ≠ k := by rintro rfl; simp [h] at prior
        simpa [ne] using prior
      · simp [slow, SourceIds.localId, h, space] at step
  refine ⟨facts.2, ?_⟩
  unfold remember
  split
  · intro p j hj
    cases hj
    exact facts.1
  · exact facts.2

/-- none is an uncached graph or object, false a subject, true a predicate. -/
abbrev Request := Option Bool × Nat

def pick (s p : Cell) : Option Bool → Cell
  | none => none
  | some false => s
  | some true => p

def plain (d : Dict) : List Request → Option (List Nat × Dict)
  | [] => some ([], d)
  | (_, k) :: xs => do
    let (i, d') ← slow d k
    let (ids, out) ← plain d' xs
    return (i :: ids, out)

def cached (d : Dict) (s p : Cell) : List Request → Option (List Nat × Dict)
  | [] => some ([], d)
  | (lane, k) :: xs => do
    let (i, d') ← lookup w d (pick s p lane) k
    let (ids, out) ← cached d'
      (if lane = some false then remember w s k i else s)
      (if lane = some true then remember w p k i else p) xs
    return (i :: ids, out)

private theorem simulate (xs : List Request) (d : Dict) (s p : Cell)
    (hs : Valid d s) (hp : Valid d p) : cached w d s p xs = plain d xs := by
  induction xs generalizing d s p with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨lane,k⟩ := x
    have valid : Valid d (pick s p lane) := by
      match lane with
      | none => simp [Valid, pick]
      | some false => exact hs
      | some true => exact hp
    rw [cached, plain, lookup_sound w d _ k valid]
    cases h : slow d k with
    | none => rfl
    | some pair =>
      obtain ⟨i,d'⟩ := pair
      obtain ⟨a,b⟩ := preserve w _ _ _ _ _ hs h
      obtain ⟨c,e⟩ := preserve w _ _ _ _ _ hp h
      simp only [Option.bind_eq_bind, Option.bind_some]
      rw [ih _ _ _ (by split <;> assumption) (by split <;> assumption)]

theorem trace (xs : List Request) (d : Dict) : cached w d none none xs = plain d xs :=
  simulate w xs d none none (by simp [Valid]) (by simp [Valid])

/-- Count calls in one lane of a successful trace. The ID returned at each
position can be arbitrary: the branch decision depends only on keys. -/
def measured (c : Cell) : List (Nat × Nat) → Nat
  | [] => 0
  | (k,i) :: xs =>
    (if (reuse w c k).isSome then 0 else 1) + measured (remember w c k i) xs

theorem lane_exact (c : Cell) (xs : List (Nat × Nat)) :
    measured w c xs = laneCalls w (c.map Prod.fst) (xs.map Prod.fst) := by
  induction xs generalizing c with
  | nil => simp [measured, laneCalls, runsFrom]
  | cons x xs ih =>
    obtain ⟨k,i⟩ := x
    rw [measured, ih]
    by_cases keep : shortIri (w k) = true
    · cases c with
      | none =>
        simp [reuse, remember, (eligible_exact _).1, keep, laneCalls, runsFrom]
        omega
      | some pair =>
        obtain ⟨p,j⟩ := pair
        by_cases eq : p = k
        · subst p
          simp [reuse, remember, (eligible_exact _).1, keep, hit_exact, laneCalls, runsFrom]
        · simp [reuse, remember, (eligible_exact _).1, keep, hit_exact, eq, laneCalls, runsFrom]
          omega
    · cases c <;> simp [reuse, remember, (eligible_exact _).1, keep, laneCalls] <;> omega

private theorem limit (xs : List Nat) :
    laneCalls w none xs ≤ xs.length := by
  let rows := xs.map fun k => (k, 0)
  have aux (c : Cell) (ys : List (Nat × Nat)) : measured w c ys ≤ ys.length := by
    induction ys generalizing c with
    | nil => simp [measured]
    | cons x ys ih =>
      obtain ⟨k,i⟩ := x
      rw [measured, List.length_cons]
      have bound := ih (remember w c k i)
      split <;> omega
  have result := aux none rows
  rw [lane_exact] at result
  simpa [rows, Function.comp_def] using result

theorem budget (s p : List Nat) (graphs active : Nat) (rows : s.length = p.length)
    (valid : graphs ≤ s.length) :
    s.length + graphs ≤ sourceCalls w s p graphs ∧
    sourceCalls w s p graphs ≤ 3 * s.length + graphs ∧
    sourceCalls w s p graphs ≤ 4 * s.length ∧
    2 * (128 + 1 + 4) * active = recentBytes active := by
  have a := limit w s
  have b := limit w p
  unfold sourceCalls recentBytes
  omega

end Cost.Recent
