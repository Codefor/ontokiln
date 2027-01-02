import DecisionRust
import crates.reasoner.src.v4.RuntimeBudget

/-! The checked-add and limit test are extracted from Rust. Source checks
tie that admission to the accumulator append and SHACL stage charges.
Allocations, UTF-8 representation and execution inside Rudof are external. -/
namespace RuntimeBudget

def machineReserve (word limit live bytes : Nat) : Option Nat :=
  if live + bytes ≤ word then
    if Captured.runtimeFits (live + bytes) limit then some (live + bytes) else none
  else none

theorem machine_exact (word limit live bytes : Nat) (representable : limit ≤ word) :
    machineReserve word limit live bytes = reserve limit live bytes := by
  unfold machineReserve reserve Captured.runtimeFits
  by_cases fits : live + bytes ≤ limit
  · simp [fits, Nat.le_trans fits representable]
  · simp [fits]

theorem separator_exact (word limit live separator value : Nat) (representable : limit ≤ word) :
    machineReserve word limit live (appendBytes true separator value) =
      if live + separator + value ≤ limit then some (live + separator + value) else none := by
  rw [machine_exact _ _ _ _ representable]
  simp [reserve, appendBytes, Nat.add_assoc]

theorem releases_exact (word limit live bytes next : Nat) (representable : limit ≤ word)
    (h : machineReserve word limit live bytes = some next) :
    next - bytes = live := by
  rw [machine_exact _ _ _ _ representable] at h
  rw [((reserve_exact _ _ _ _).mp h).2, release_restores]

theorem counterruntimeceiling : machineReserve 20 11 5 6 = some 11 := by decide

/-- Use the captured pre-scan fee after the local room check. The Pack
range supplies the physical width, including duplicate named-graph rows. -/
def machineClassProjection (word room used limit width : Nat) : ClassProjection :=
  if width ≤ room then
    match machineReserve word limit used (Captured.classWidth width) with
    | some next => .scan (room - width) next
    | none => .stopped
  else .fallback

theorem class_projection_exact (word room used limit width : Nat) (representable : limit ≤ word) :
    machineClassProjection word room used limit width = classProjection room used limit width := by
  unfold machineClassProjection classProjection
  rw [show Captured.classWidth width = width from rfl, machine_exact _ _ _ _ representable]
  by_cases fits : width ≤ room
  · simp [fits] <;> cases reserve limit used width <;> rfl
  · simp [fits]

theorem counterclasswidth : machineClassProjection 10 7 4 5 2 = .stopped := by decide

end RuntimeBudget

namespace RuntimeBudget

/-- Iterate the extracted checked addition. The AST checks at both charge
sites fix the ordering of the per-stage guard, request guard and writes.
This proof assumes the caller supplied every charge in execution order. -/
def machineRun (word limit : Nat) (used : Nat) : List Nat → Option Nat
  | [] => some used
  | n :: rest => (machineReserve word limit used n).bind fun next =>
      machineRun word limit next rest

theorem shared_exact (word limit used : Nat) (charges : List Nat)
    (representable : limit ≤ word) (initial : used ≤ limit) :
    machineRun word limit used charges = remainingRun limit used charges := by
  induction charges generalizing used with
  | nil => simp [machineRun, remainingRun, initial]
  | cons n rest ih =>
    rw [machineRun, machine_exact _ _ _ _ representable]
    by_cases h : used + n ≤ limit
    · simp only [reserve, h, ↓reduceIte, Option.bind_some]
      rw [ih _ h]
      simp only [remainingRun, List.sum_cons, Nat.add_assoc]
      <;> rfl
    · have fail : ¬used + (n + rest.sum) ≤ limit := by omega
      simp [reserve, h, remainingRun, fail]

end RuntimeBudget
