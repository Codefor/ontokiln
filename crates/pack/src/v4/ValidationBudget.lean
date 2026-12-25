import Std

namespace PackValidation

/-- Check before the first item and after each full group of 256. -/
def due (position : Nat) : Bool := decide (position % 256 = 0)

def canReturn (valid live : Bool) : Bool := valid && live

inductive IndexError where
  | rowId
  | order
  deriving DecidableEq

/-- An absent key denotes an out-of-bounds row ID. A present key must
strictly follow the previous key, including when it starts a new window. -/
def scan : Option Nat → List (Option Nat) → Except IndexError (Option Nat)
  | previous, [] => .ok previous
  | _, none :: _ => .error .rowId
  | previous, some current :: rest =>
      if previous.any (fun key => key ≥ current) then .error .order
      else scan (some current) rest

end PackValidation
