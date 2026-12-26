import DecisionRust
import src.engine.Cost

/-! Execution::{charge,measure} on one resource at a time. The meter and
probe syntax fixes field selection, cap, reason, first-stop handling and
the read-only snapshots. scan_requests uses the unbounded case. We count
events presented to that resource, not wall time or internal iterator work. -/
namespace Cost.Stage

def tick (limit : Option Nat) (s : Nat × Bool) : Nat × Bool :=
  if s.2 then s
  else if limit.any (Captured.overBudget s.1) then (s.1,true)
  else (min (s.1 + Captured.increment) (2^64-1), false)

def meter (limit : Option Nat) : Nat → Nat × Bool
  | 0 => (0,false)
  | k+1 => tick limit (meter limit k)

theorem counterincrement : meter (some 2) 1 = (1,false) := by decide

theorem exact (limit : Option Nat) (fits : ceiling limit < 2^64) (n : Nat) :
    meter limit n = (charged limit n, denied limit n) := by
  induction n with
  | zero => cases limit <;> simp [meter, charged, denied]
  | succ n ih =>
    rw [meter, ih]
    cases limit with
    | none =>
      simp [tick, Captured.increment, denied, charged, ceiling]
      omega
    | some cap =>
      simp [tick, Captured.increment, Captured.overBudget, denied, charged, ceiling] at *
      split
      · simp; omega
      · split <;> simp <;> omega

theorem boundary (cap n : Nat) (fits : cap < 2^64) :
    (meter (some cap) n).1 ≤ cap ∧
    ((meter (some cap) n).2 = true ↔ cap < n) ∧
    meter (some cap) cap = (cap,false) ∧
    meter (some cap) (cap+1) = (cap,true) := by
  simp [exact (some cap) (by simpa [ceiling] using fits), charged, denied, ceiling]
  omega

def delta : Resource → Nat → Nat → Nat
  | .requests => Captured.requestsDelta
  | .scans => Captured.scansDelta
  | .plan => Captured.planDelta
  | .joins => Captured.joinsDelta
  | .paths => Captured.pathsDelta
  | .sorts => Captured.sortsDelta

theorem counterdelta : delta .sorts 9 4 = 5 := by decide
theorem counterjoins : delta .joins 4 3 = 1 := by decide

/-- The subtraction in every measured field is safe, including at saturation. -/
theorem marginal (r : Resource) (limit : Option Nat) (fits : ceiling limit < 2^64)
    (prior n : Nat) :
    let a := (meter limit prior).1
    let b := (meter limit (prior+n)).1
    a ≤ b ∧ b < 2^64 ∧ delta r b a = contribution limit prior n ∧
    a + delta r b a = b := by
  have sub (a b) : delta r b a = b - a := by cases r <;> rfl
  simp only [exact limit fits, charged, contribution, sub]
  omega

def reported (r : Resource) (limit : Option Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | k, n::ns =>
    delta r (meter limit (k+n)).1 (meter limit k).1 :: reported r limit (k+n) ns

/-- Sequential, nonoverlapping stage reports telescope. Nested intervals
must not be added twice. The final query is an unreported suffix. -/
theorem telescope (r : Resource) (limit : Option Nat) (fits : ceiling limit < 2^64)
    (prior : Nat) (stages : List Nat) :
    (meter limit prior).1 + (reported r limit prior stages).sum =
      (meter limit (prior + stages.sum)).1 := by
  induction stages generalizing prior with
  | nil => simp [reported]
  | cons n ns ih =>
    simp only [reported, List.sum_cons, ← Nat.add_assoc]
    rw [(marginal r limit fits prior n).2.2.2, ih]

theorem total (r : Resource) (limit : Option Nat) (fits : ceiling limit < 2^64)
    (stages : List Nat) (last : Nat) :
    (reported r limit 0 stages).sum + contribution limit stages.sum last =
      charged limit (stages.sum + last) := by
  have h := telescope r limit fits 0 stages
  simp only [meter, Nat.zero_add] at h
  obtain ⟨_,_,eq,add⟩ := marginal r limit fits stages.sum last
  rw [h, ← eq, add, exact limit fits]

end Cost.Stage
