import DecisionRust
import src.engine.Cost

/-! One finite request budget. AP11 checks charge, the retain/peak order,
the release exception to the stop latch, and Buffer::{retain,release,drop}.
We prove refinement on legal aggregate events, not a theorem about Drop
being called by the host, or the allocation policy of the process. -/
namespace Cost.Meter

/-- Nat subtraction represents Rust subtraction only when release fits.
This is the successful subtraction branch. K13 checks the admission
guard and the failed-return branch before invoking this transition. -/
def applyEvent (cap : Nat) (s : Ledger) : Event → Ledger
  | .retain =>
    if s.stopped || Captured.overBudget s.live cap then { s with stopped := true }
    else ⟨min (s.live+1) (2^64-1), Captured.peak s.peak s.live, false⟩
  | .release n => { s with live := Captured.release s.live n }
  | .stop => { s with stopped := true }

theorem countermeter : (applyEvent 3 ⟨1,1,false⟩ .retain).live = 2 := by decide

theorem no_wrap (cap : Nat) (s : Ledger) (fits : cap < 2^64)
    (allowed : Captured.overBudget s.live cap = false) :
    s.live+1 ≤ cap ∧ min (s.live+1) (2^64-1) = s.live+1 := by
  simp [Captured.overBudget] at allowed
  omega

theorem event {cap : Nat} (fits : cap < 2^64) {s t : Ledger} (h : Valid cap s)
    {e : Event} (ok : step cap s e = some t) :
    applyEvent cap s e = t ∧ Valid cap t ∧ s.peak ≤ t.peak ∧
    (s.stopped → t.stopped ∧ t.live ≤ s.live) := by
  unfold Valid at *
  cases e with
  | retain =>
    simp [step, Nat.lt_succ_iff] at ok
    split at ok
    · next block =>
        cases ok
        simp [applyEvent, Captured.overBudget, block]
        omega
    · next free =>
        cases ok
        have st : s.stopped = false := Bool.eq_false_iff.mpr (not_or.mp free).1
        have lt := Nat.lt_of_not_ge (not_or.mp free).2
        simp [applyEvent, Captured.overBudget, Captured.peak, st, Nat.not_le.mpr lt]
        omega
  | release n =>
    simp [step] at ok
    obtain ⟨h₁,rfl⟩ := ok
    simp [applyEvent, Captured.release]
    omega
  | stop =>
    simp [step] at ok
    subst t
    simp [applyEvent, h]

theorem trace {cap : Nat} (fits : cap < 2^64) (xs : List Event)
    {s t : Ledger} (h : Valid cap s) (ok : xs.foldlM (step cap) s = some t) :
    xs.foldl (applyEvent cap) s = t ∧ Valid cap t ∧ s.peak ≤ t.peak ∧
    (s.stopped → t.stopped ∧ t.live ≤ s.live) := by
  induction xs generalizing s with
  | nil =>
    simp at ok
    subst t
    simp [h]
  | cons e es ih =>
    cases he : step cap s e with
    | none => simp [List.foldlM_cons, he] at ok
    | some u =>
      simp [List.foldlM_cons, he] at ok
      obtain ⟨eq, hu, p, latch⟩ := event fits h he
      obtain ⟨eq', ht, p', latch'⟩ := ih hu ok
      rw [List.foldl_cons, eq, eq']
      refine ⟨rfl, ht, Nat.le_trans p p', fun st => ?_⟩
      obtain ⟨a,b⟩ := latch st
      obtain ⟨c,d⟩ := latch' a
      exact ⟨c, Nat.le_trans d b⟩

theorem bounded {cap : Nat} (fits : cap < 2^64) (xs : List Event)
    {t : Ledger} (ok : run cap xs = some t) :
    xs.foldl (applyEvent cap) empty = t ∧ t.live ≤ t.peak ∧ t.peak ≤ cap :=
  ⟨(trace fits xs (s := empty) (by simp [Valid, empty]) ok).1,
    (trace fits xs (s := empty) (by simp [Valid, empty]) ok).2.1⟩

/-- Every order of outstanding frame drops gives back exactly their sum.
No underflow, no change to sibling occupancy, peak or the stop flag. -/
theorem cleanup (cap : Nat) (s : Ledger) (held : List Nat) (others : Nat)
    (balance : s.live = held.sum + others) :
    let releases := held.map Event.release
    let final := { s with live := others }
    releases.foldlM (step cap) s = some final ∧
    releases.foldl (applyEvent cap) s = final := by
  induction held generalizing s with
  | nil =>
    simp at balance
    cases s
    simp_all
  | cons n rest ih =>
    simp only [List.sum_cons] at balance
    have safe : n ≤ s.live := by omega
    have next := ih (s := {s with live := s.live - n}) (by simp; omega)
    simpa [List.foldlM_cons, step, safe, applyEvent, Captured.release] using next

/-- Reserve a fixed per-entry charge for variable-width operators only
when the caller supplies a verified payload bound. This says nothing about
unaccounted allocations, free pages or RSS. -/
theorem payload {cap : Nat} (fits : cap < 2^64) (xs : List Event)
    {t : Ledger} (ok : run cap xs = some t) (width : Nat) (bytes : List Nat)
    (count : bytes.length = t.live) (each : ∀ b ∈ bytes, b ≤ width) :
    bytes.sum ≤ cap * width := by
  obtain ⟨_, a, b⟩ := bounded fits xs ok
  have aux (ys : List Nat) (hw : ∀ y ∈ ys, y ≤ width) :
      ys.sum ≤ ys.length * width := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have first := hw y (by simp)
      have rest := ih (fun z hz => hw z (by simp [hz]))
      rw [List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  exact Nat.le_trans (aux _ each) (Nat.mul_le_mul_right _ (by omega))

end Cost.Meter
