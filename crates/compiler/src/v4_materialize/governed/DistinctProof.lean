import DecisionRust
import src.engine.Cost

/-! K19. The bitmap has one sentinel after the canonical dictionary.
An ordered stream uses only the last key. Membership of the table is
conditional on exact comparison of all projected IDs after collisions.
This file does not verify the parser, index-order witness or Vec writes. -/
namespace Cost.Distinct

theorem counterbitmap : Captured.bitmapWords 32 = 2 := by decide
theorem counterentry : Captured.entryWords 2 = 3 := by decide
theorem counterbits : Captured.preferBits 3 4 = true := by decide
theorem counterabsent : Captured.keepKey true false false = false := by decide

theorem accept (count bound seen : Bool) :
    Captured.keepKey count bound seen = keepDistinct count bound seen := by
  cases count <;> cases bound <;> cases seen <;> decide

theorem bitmap (terms : Nat) : Captured.bitmapWords terms = seenWords terms := by
  unfold Captured.bitmapWords seenWords
  omega

theorem minimal (terms : Nat) :
    terms / 32 < Captured.bitmapWords terms ∧
    ∀ smaller < Captured.bitmapWords terms, smaller * 32 ≤ terms := by
  rw [bitmap]
  unfold seenWords
  constructor
  · omega
  · intro smaller h
    omega

theorem address (terms key : Nat) (inRange : key ≤ terms) :
    key / 32 < Captured.bitmapWords terms ∧ key % 32 < 32 ∧
    key / 32 * 32 + key % 32 = key := by
  have h := (minimal terms).1
  omega

theorem width (columns : Nat) :
    Captured.entryWords columns = linkedWords columns := by
  unfold Captured.entryWords linkedWords
  omega

theorem machine (terms columns : Nat) (ids : terms < 2^32) (projection : columns ≤ 64) :
    terms + 32 < 2^64 ∧ Captured.bitmapWords terms < 2^32 ∧
    Captured.entryWords columns ≤ 65 := by
  unfold Captured.bitmapWords Captured.entryWords
  omega

theorem choice (dense sparse : Nat) :
    Captured.preferBits dense sparse = useBits dense sparse ∧
    (if Captured.preferBits dense sparse then dense else sparse) = min dense sparse := by
  simp [Captured.preferBits, useBits]
  split <;> omega

/-- A nondecreasing first key suffices, including duplicate keys produced
by arbitrary inner probes. History is newest first. -/
theorem runs (count : Bool) (key : Nat) (history : List Nat)
    (ordered : (key :: history).Pairwise (· ≥ ·)) :
    Captured.keepKey count true (decide (history.head? = some key)) =
      keepDistinct count true (decide (key ∈ history)) := by
  rw [accept]
  have same : history.head? = some key ↔ key ∈ history := by
    cases history with
    | nil => simp
    | cons last rest =>
      simp only [List.pairwise_cons] at ordered
      have le := ordered.1 last (by simp)
      simp only [List.head?_cons, Option.some.injEq, List.mem_cons]
      constructor
      · intro h
        exact Or.inl h.symm
      · rintro (h|h)
        · exact h.symm
        · exact Nat.le_antisymm le (ordered.2.1 key h)
  simp only [same]

/-- Compose the same Rust price predicate twice, including when the
ordered scan is the sole plan that fits. -/
def comparePlans (first other : Option Nat) :=
  if Captured.preferHash first.isSome other.isSome (first.getD 0) (other.getD 0)
  then other else first

theorem compare_min (first other : Option Nat) :
    comparePlans first other = cheaper first other := by
  cases first <;> cases other <;> simp [comparePlans, Captured.preferHash, cheaper]
  split <;> simp <;> omega

theorem portfolio (bind hashed ordered : Option Nat) :
    comparePlans (comparePlans bind hashed) ordered = cheaper (cheaper bind hashed) ordered := by
  rw [compare_min, compare_min]

end Cost.Distinct
