import Std

/-! The observable outcome of controlled::query, query_bound and
query_with_derived. Inputs are a logical answer and the actually observed
work trace. This does not model SPARQL planning, a clock or thread scheduling.
Only attempted work up to the last observed check belongs in the trace. -/
namespace ProductControl

inductive Kind where
  | scan | plan | join | path | sort | buffer
  deriving DecidableEq, Repr

inductive Demand where
  | cancel | deadline
  -- Absolute requested usage across the whole chain. Buffer is simultaneous
  -- occupancy; the other five counters are cumulative.
  | work (kind : Kind) (requested : Nat)
  deriving DecidableEq, Repr

structure Limits where
  cap : Kind → Option Nat := fun _ => none
  rows : Option Nat := none
  truncate : Bool := false

inductive Answer (α : Type) where
  | ask (value : Bool)
  | select (rows : List α)
  deriving DecidableEq

inductive Result (α : Type) where
  | complete (answer : Answer α)
  | truncated (rows : List α)
  | stopped (reason : Demand)
  | resultLimit
  | failed
  deriving DecidableEq

variable {α : Type}

def over (cap : Option Nat) (n : Nat) := cap.any fun limit => decide (limit < n)

def blocks (limits : Limits) : Demand → Bool
  | .cancel | .deadline => true
  | .work k n => over (limits.cap k) n

def publish (limits : Limits) (trace : List Demand) (answer : Option (Answer α)) : Result α :=
  match trace.find? (blocks limits) with
  | some event => .stopped event
  | none => match answer with
    | none => .failed
    | some (.ask b) => .complete (.ask b)
    | some (.select rows) =>
      if over limits.rows rows.length then
        if limits.truncate then .truncated (rows.take (limits.rows.getD 0)) else .resultLimit
      else .complete (.select rows)

def Fits (limits : Limits) : Answer α → Prop
  | .ask _ => True
  | .select xs => ∀ n, limits.rows = some n → xs.length ≤ n

def Allowed (limits : Limits) (trace : List Demand) : Prop :=
  ∀ e ∈ trace, ∃ k n, e = .work k n ∧ ∀ bound, limits.cap k = some bound → n ≤ bound

theorem over_iff (limit : Option Nat) (n : Nat) :
    over limit n = false ↔ ∀ bound, limit = some bound → n ≤ bound := by
  cases limit <;> simp [over]

theorem allowed_iff (l : Limits) (trace : List Demand) :
    trace.find? (blocks l) = none ↔ Allowed l trace := by
  rw [List.find?_eq_none]
  unfold Allowed
  apply forall_congr'
  intro e
  apply forall_congr'
  intro _
  cases e <;> simp [blocks, over_iff, and_assoc]

/-- Success is equivalent to the plain answer and satisfaction of every
observed budget. ASK does not consume a SELECT solution. -/
theorem complete_iff (l : Limits) (trace : List Demand) (raw : Option (Answer α)) (a : Answer α) :
    publish l trace raw = .complete a ↔ raw = some a ∧ Allowed l trace ∧ Fits l a := by
  rw [← allowed_iff]
  unfold publish
  cases trace.find? (blocks l) with
  | some => simp
  | none =>
    cases raw with
    | none => simp
    | some b =>
      cases b <;> cases a <;> simp [Fits, ← over_iff] <;> grind

/-- A cancelled or over-budget stage suppresses even a successful result.
Adding later events cannot change the first reason. -/
theorem first_stop (l : Limits) (earlier later : List Demand) (event : Demand)
    (ok : Allowed l earlier) (halt : blocks l event = true) (raw : Option (Answer α)) :
    publish l (earlier ++ event :: later) raw = .stopped event := by
  simp [publish, List.find?_append, (allowed_iff _ _).mpr ok, halt]

theorem truncated_iff (l : Limits) (trace : List Demand) (xs ys : List α) :
    publish l trace (some (.select xs)) = .truncated ys ↔
    Allowed l trace ∧ l.truncate = true ∧
      ∃ n, l.rows = some n ∧ n < xs.length ∧ ys = xs.take n := by
  rw [← allowed_iff]
  unfold publish
  cases trace.find? (blocks l) <;> cases hr : l.rows <;> cases ht : l.truncate <;>
    simp [over] <;> grind

/-- Only complete results may become inputs to a comparison or a scenario. -/
def forAnalysis : Result α → Option (Answer α)
  | .complete a => some a
  | _ => none

theorem analysis_iff (l : Limits) (trace : List Demand) (raw : Option (Answer α)) (a : Answer α) :
    forAnalysis (publish l trace raw) = some a ↔
    raw = some a ∧ Allowed l trace ∧ Fits l a := by
  rw [← complete_iff]
  cases publish l trace raw <;> simp [forAnalysis]

end ProductControl
