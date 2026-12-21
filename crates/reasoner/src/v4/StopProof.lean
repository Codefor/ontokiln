import DecisionRust
import src.engine.Control
import src.engine.ContractDecisions

namespace CoreV4.AP11

theorem boundary (used limit : Nat) :
    Captured.overBudget used limit = ContractDecisions.overBudget used limit ∧
    Captured.overRows used limit = ContractDecisions.overBudget used limit := by
  simp [Captured.overBudget, Captured.overRows, ContractDecisions.overBudget, Nat.lt_succ_iff]

/-- Saturation cannot hide the first violation of a bounded counter. -/
theorem bounded_increment (used limit : Nat) (bounded : limit < 2^64)
    (next : Captured.overBudget used limit = false) :
    used + 1 ≤ limit ∧ used + 1 < 2^64 := by
  simp [Captured.overBudget] at next
  omega

theorem stop_wins {α : Type} (result : Option α) :
    Captured.deliver true result = none ∧ Captured.deliver false result = result := by
  exact ⟨rfl,rfl⟩

theorem usage (limit : Option Nat) (used : Nat) :
    limit.any (Captured.overBudget used) = ProductControl.over limit (used + 1) := by
  cases limit <;> simp [ProductControl.over, Captured.overBudget, Nat.lt_succ_iff]

theorem counter11 : Captured.overBudget 3 3 = true := by decide

open ProductControl

theorem poll (ok allowed : Bool) (now cap : Nat) :
    (Captured.planDenied ok allowed = true ↔ ok ∧ ¬allowed) ∧
    (Captured.timeout now cap = true ↔ cap ≤ now) := by
  simp [Captured.planDenied, Captured.timeout]

/-- A frame accounts only for its own live entries. The other concurrent
frames need not be empty. A partial drain and a subsequent drop preserve
both their occupancy and the previous peak. -/
theorem frame (others held released prior : Nat) (h : released ≤ held + 1) :
    Captured.release (Captured.release (others + held + 1) released)
      (held + 1 - released) = others ∧
    Captured.peak prior (others + held) = max prior (others + (held + 1)) := by
  unfold Captured.release Captured.peak
  omega

def latch (prior : Option Demand) (fault : Demand) :=
  if Captured.latch prior.isNone then some fault else prior

def attempt (l : Limits) (prior : Option Demand) (d : Demand) :=
  match d with
  | .cancel | .deadline => latch prior d
  | .work k n =>
    if n ≠ 0 && (l.cap k).any (Captured.overBudget (n - 1)) then latch prior d else prior

theorem one_event (l : Limits) (prior : Option Demand) (d : Demand) :
    attempt l prior d = prior.or (if blocks l d then some d else none) := by
  cases d with
  | cancel | deadline => cases prior <;> rfl
  | work k n =>
    cases h : l.cap k with
    | none => cases prior <;> simp [attempt, h, blocks, over]
    | some limit =>
      cases prior <;> cases n <;>
        simp [attempt, h, blocks, over, latch, Captured.latch, Captured.overBudget, Nat.lt_succ_iff]

theorem sticky (l : Limits) (trace : List Demand) (prior : Option Demand) :
    trace.foldl (attempt l) prior = prior.or (trace.find? (blocks l)) := by
  induction trace generalizing prior with
  | nil => cases prior <;> rfl
  | cons d ds ih =>
    rw [List.foldl_cons, ih, one_event, List.find?_cons]
    cases prior <;> cases blocks l d <;> rfl

def consume (l : Limits) (n : Nat) : List α → ProductControl.Result α
  | [] => .complete (.select [])
  | x::xs =>
    if l.rows.any (Captured.overRows n) then
      if l.truncate then .truncated [] else .resultLimit
    else match consume l (n+1) xs with
      | .complete (.select ys) => .complete (.select (x::ys))
      | .truncated ys => .truncated (x::ys)
      | other => other

theorem collect_rows (l : Limits) (xs : List α) (n : Nat) (fits : ∀ m, l.rows = some m → n ≤ m) :
    consume l n xs =
      if over l.rows (n+xs.length) then
        if l.truncate then .truncated (xs.take (l.rows.getD 0 - n)) else .resultLimit
      else .complete (.select xs) := by
  induction xs generalizing n with
  | nil =>
    have ok := (over_iff l.rows n).mpr fits
    simp [consume, ok]
  | cons x xs ih =>
    rw [consume]
    cases h : l.rows with
    | none => simp [ih _ (by simp [h]), h, over]
    | some cap =>
      have le := fits _ h
      by_cases eq : n = cap
      · subst cap
        simp [Captured.overRows, over]
      · have next : ∀ m, l.rows = some m → n+1 ≤ m := by simp [h]; omega
        have ne : ¬cap ≤ n := by omega
        have delta : cap-n = (cap-(n+1))+1 := by omega
        rw [ih _ next, h]
        simp [Captured.overRows, ne, over, delta, Nat.add_assoc, Nat.add_comm 1]
        by_cases overCap : cap < n + (xs.length + 1) <;> cases l.truncate <;> simp [overCap]

def finish (l : Limits) (trace : List Demand) (raw : Option (Answer α)) : ProductControl.Result α :=
  match trace.foldl (attempt l) none with
  | some d => .stopped d
  | none => match Captured.deliver false raw with
    | none => .failed
    | some (.ask b) => .complete (.ask b)
    | some (.select xs) => consume l 0 xs

theorem outcome (l : Limits) (trace : List Demand) (raw : Option (Answer α)) :
    finish l trace raw = publish l trace raw := by
  unfold finish publish
  rw [sticky]
  cases trace.find? (blocks l) with
  | some => rfl
  | none =>
    cases raw with
    | none => rfl
    | some a =>
      cases a with
      | ask => rfl
      | select xs => simp [Option.or, Captured.deliver, collect_rows l xs 0 (by simp)]

theorem counter11stop : Captured.latch true = true := by decide

theorem first_failure (prior : Option Nat) (fault : Nat) :
    (if Captured.latch prior.isNone then some fault else prior) =
      ContractDecisions.firstFailure prior fault := by
  cases prior <;> rfl

/-- Each bottom-up merge consumes the lesser front index, preferring
the left side on equal keys. The tail is copied without comparisons. -/
def chargedMerge (le : α → α → Bool) : List α → List α → List α × Nat
  | [], ys => (ys, 0)
  | x::xs, [] => (x::xs, 0)
  | x::xs, y::ys =>
    if le x y then
      let r := chargedMerge le xs (y::ys)
      (x::r.1,r.2+1)
    else
      let r := chargedMerge le (x::xs) ys
      (y::r.1,r.2+1)

theorem comparisons (le : α → α → Bool) (xs ys : List α) :
    (chargedMerge le xs ys).1 = List.merge xs ys le ∧
    (chargedMerge le xs ys).2 ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [chargedMerge]
  | cons x xs ih =>
    induction ys with
    | nil => simp [chargedMerge]
    | cons y ys step =>
      have l := ih (y::ys)
      by_cases h : le x y <;>
        simp [chargedMerge,h] at step l ⊢ <;> grind

theorem ordered (le : α → α → Bool) (xs ys : List α)
    (trans : ∀ a b c, le a b → le b c → le a c)
    (total : ∀ a b, le a b || le b a)
    (left : xs.Pairwise (fun a b => le a b = true)) (right : ys.Pairwise (fun a b => le a b = true)) :
    let rows := (chargedMerge le xs ys).1
    rows.Perm (xs ++ ys) ∧ rows.Pairwise (fun a b => le a b = true) := by
  simp only [(comparisons le xs ys).1]
  exact ⟨List.merge_perm_append le, List.pairwise_merge trans total xs ys left right⟩

end CoreV4.AP11
