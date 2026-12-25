import Std

namespace BuildBudget

/-- Both source-term spelling and quad remapping observe the budget before
the first item and at each subsequent window boundary. -/
def checksBefore (completed : Nat) : Bool := decide (completed % 256 = 0)

/-- Pack construction requires successful materialization and a live request.
A completed Pack still needs a live request before an Engine is delivered. -/
def canPack (materialized live : Bool) : Bool := materialized && live
def canDeliver (complete live : Bool) : Bool := complete && live

end BuildBudget

namespace BuildSort

/-- A live build can sort at most 8,192 source occurrences before the next
request check. The final run is only as long as the remaining input. -/
def runRows (left : Nat) : Nat := min left 8192

/-- Each live step sorts a nonempty run. A stop prevents further sorting. -/
def startsRun (left : Nat) (live : Bool) : Bool := decide (0 < left) && live

/-- For individually sorted runs, a least head is a least remaining key.
Occurrence payloads do not participate in the canonical quad order. -/
def leastKey (key : α → Nat) (chosen : α) (remaining : List (List α)) : Prop :=
  ∀ run ∈ remaining, ∀ item ∈ run, key chosen ≤ key item

end BuildSort
