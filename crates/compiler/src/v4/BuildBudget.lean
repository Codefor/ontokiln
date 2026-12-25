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
