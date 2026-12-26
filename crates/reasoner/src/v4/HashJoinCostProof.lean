import DecisionRust
import src.engine.Cost

/-! Spareval hash inner joins and unconditional left joins. A bucket stores
compatibility outcomes in insertion order. The first component counts
successful outputs as a list, the second counts all examined candidates.
The probe charge and immediate yield are pinned in the Rust syntax. We
assume a stable bucket, pure tuple compatibility and an accepted charge
per visit. K12 covers the work budget. Conditional expressions stay eager. -/
namespace Cost.HashJoin

/-- A suffix of the reverse traversal, with the actual Rust subscript
applied to the unvisited prefix in its original storage order. -/
def scan (outer : Bool) (probe : Nat) :
    List (Option Nat) → Bool → Nat → List Nat × Nat
  | _, _, 0 => ([], 0)
  | [], fresh, _+1 =>
    (if Captured.hashFallback outer fresh then [probe] else [], 0)
  | x::xs, fresh, want+1 =>
    let slot := Captured.hashSlot (xs.length+1)
    match ((x::xs).reverse[slot]?).join with
    | none =>
      let rest := scan outer probe xs fresh (want+1)
      (rest.1, rest.2 + 1)
    | some row =>
      let rest := if Captured.hashResume slot then scan outer probe xs false want else ([],0)
      (row :: rest.1, rest.2 + 1)

theorem counterbucket : (scan false 0 [some 3, none, some 2] true 1) = ([3],1) := by decide
theorem counterresume : (scan false 0 [some 7, some 7] true 2) = ([7,7],2) := by decide
theorem counterfallback : (scan false 5 [none] true 1) = ([],1) := by decide

theorem cursor (x : Option Nat) (xs : List (Option Nat)) :
    let slot := Captured.hashSlot (xs.length+1)
    slot < xs.length+1 ∧ slot = xs.length ∧
    ((x::xs).reverse[slot]?).join = x ∧
    (Captured.hashResume slot ↔ xs ≠ []) := by
  simp only [Captured.hashSlot, Nat.add_sub_cancel]
  rw [List.getElem?_reverse (by simp)]
  simp [Captured.hashResume, List.length_pos_iff]

/-- The exact recurrence follows the actual cursor, including mismatches.
Reaching the first compatible row clears the optional fallback forever. -/
theorem step (outer fresh : Bool) (probe want : Nat) (x : Option Nat)
    (xs : List (Option Nat)) :
    scan outer probe (x::xs) fresh (want+1) =
      match x with
      | none =>
        let tail := scan outer probe xs fresh (want+1)
        (tail.1, tail.2+1)
      | some y =>
        let tail := scan outer probe xs false want
        (y::tail.1, tail.2+1) := by
  rw [scan]
  simp only [(cursor x xs).2.2.1]
  cases x with
  | none => rfl
  | some y =>
    by_cases h : xs = []
    · subst xs
      cases want <;> simp [scan, Captured.hashFallback, Captured.hashSlot, Captured.hashResume]
    · simp [(cursor (some y) xs).2.2.2.mpr h]

private theorem answers (outer : Bool) (probe : Nat) (xs : List (Option Nat))
    (fresh : Bool) (want : Nat) :
    (scan outer probe xs fresh want).1 =
      (hashRows (outer && fresh) probe xs.reverse).take want := by
  induction xs generalizing fresh want with
  | nil =>
    cases want <;> simp [scan, hashRows, Captured.hashFallback]
    split <;> simp
  | cons x xs ih =>
    cases want with
    | zero => simp [scan]
    | succ want =>
      rw [step]
      cases x <;> simp [ih, hashRows, List.filterMap_reverse]

/-- All prefixes, including zero demand, duplicate results and exhaustion. -/
theorem prefix_exact (outer : Bool) (probe want : Nat) (bucket : List (Option Nat)) :
    (scan outer probe bucket.reverse true want).1 =
      (hashRows outer probe bucket).take want := by
  simpa using answers outer probe bucket.reverse true want

private theorem cost (outer : Bool) (probe : Nat) (xs : List (Option Nat))
    (fresh : Bool) (want k : Nat) :
    (scan outer probe xs fresh want).2 ≤ k ↔
      xs.length ≤ k ∨ want ≤ ((xs.take k).filterMap id).length := by
  induction xs generalizing fresh want k with
  | nil => cases want <;> simp [scan]
  | cons x xs ih =>
    cases want with
    | zero => simp [scan]
    | succ want =>
      rw [step]
      cases x <;> cases k <;> simp [ih]

/-- Tight, data-dependent count. Every smaller prefix is insufficient. -/
theorem minimal (outer : Bool) (probe want k : Nat) (bucket : List (Option Nat)) :
    (scan outer probe bucket.reverse true want).2 ≤ k ↔ enough bucket want k := by
  simpa [enough] using cost outer probe bucket.reverse true want k

theorem visits (outer : Bool) (probe want : Nat) (bucket : List (Option Nat)) :
    (scan outer probe bucket.reverse true want).2 ≤ bucket.length :=
  (minimal ..).2 (Or.inl (Nat.le_refl _))

/-- One matching last entry suffices for LIMIT 1 at arbitrary fan-out. -/
theorem first (outer : Bool) (probe y : Nat) (prior : List (Option Nat)) :
    scan outer probe (prior ++ [some y]).reverse true 1 = ([y],1) := by
  simp [step, scan]

end Cost.HashJoin
