import Std

namespace BuildBudget

/-- Both source-term spelling and quad remapping observe the budget before
the first item and at each subsequent window boundary. -/
def checksBefore (completed : Nat) : Bool := decide (completed % 256 = 0)

/-- Only the sole document can provide the whole word count without visiting
another document. Its live check precedes the reservation. -/
def reserveSingleSource (documents : Nat) : Bool :=
  decide (0 < documents ∧ documents < 2)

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

namespace SaturationControl

/-- Each pivot or candidate visit consumes one slot. Exhausting a window
requires a live request before admitting the next visit. -/
def slotsAfter (remaining : Nat) (live : Bool) : Option Nat :=
  if remaining = 0 then
    if live then some 255 else none
  else
    some (remaining - 1)

/-- An unfinished evaluation cannot advance the frontier. -/
def mayAdvance (roundDone live : Bool) : Bool := roundDone && live

/-- Replay the visits of a live traversal. Each admitted visit retains
its value and position. Semantic failure and accepted leaf emission are
handled by the ordinary join primitives. -/
def replay (step : Nat → Bool → Option Nat) : List α → Nat → Option (List α)
  | [], _ => some []
  | visit :: tail, remaining => do
      let next ← step remaining true
      let rest ← replay step tail next
      pure (visit :: rest)

end SaturationControl

namespace BuildFrontier

/-- A stopped request admits no initial fact occurrences. A live request
may index up to 4,096 remaining occurrences before polling again. -/
def seedRows (left : Nat) (live : Bool) : Nat :=
  if live then min 4096 left else 0

/-- Reserve for the next batch only when it crosses the checked short-sort
window and the request is still live. -/
def reserveRows (fresh : Nat) (live : Bool) : Nat :=
  if fresh ≤ 4096 ∨ ¬live then 0 else fresh

/-- A replacement must fit both the occupied rows and the pending frontier.
An adequate current capacity needs no replacement. -/
def rebuildTarget (occupied fresh capacity limit : Nat) : Option Nat :=
  let required := occupied + fresh
  if required ≤ limit ∧ capacity < required then some required else none

/-- The fact recorded for an accepted append is the last fact of the
resulting relation. Earlier row IDs keep their facts. -/
def appendFact {α : Type} (rows : List α) (fact : α) : Option α :=
  (rows ++ [fact]).getLast?

/-- A bucket exposes its eligible rows in their original order. -/
def suffixRows (ids : List Nat) (first : Nat) : List Nat :=
  ids.filter (fun row => decide (first ≤ row))

/-- Check before filtering or installing the first row of a new window. -/
def mayVisit (processed : Nat) (live : Bool) : Bool :=
  live || decide (processed % 4096 ≠ 0)

/-- Each sort observes the request and then processes at most this many rows. -/
def sortRows (left : Nat) : Nat := min left 4096

/-- Consuming the last head removes its run. Otherwise expose the next row. -/
def successor (position endOfRun : Nat) : Option Nat :=
  if position + 1 = endOfRun then none else some (position + 1)

end BuildFrontier
