import Std

namespace WordOrder

/-- The numeric key reads a fixed-width prefix, treating absent bytes as zero.
Equal keys require the complete byte comparison, including the length. -/
def pad : Nat → List Nat → List Nat
  | 0, _ => []
  | count + 1, [] => 0 :: pad count []
  | count + 1, byte :: rest => byte :: pad count rest

def windowRows (left : Nat) : Nat := min left 4096

def publishes (allocated stayedLive : Bool) : Bool := allocated && stayedLive

end WordOrder
