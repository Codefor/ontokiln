module
prelude
public import Init.Core
public import Init.Data.Nat.Basic

@[expose] public section

namespace PackKeyOrder

/-- Independent ordering of four unsigned 32-bit coordinates, most significant first. -/
def rank (a b c g : Nat) : Nat :=
  ((a * 4294967296 + b) * 4294967296 + c) * 4294967296 + g

def graphAtMost (g high : Nat) : Bool := decide (g ≤ high)

/-- A key is at most another when its first differing digit is smaller,
or all four digits agree. Unlike the Rust implementation, this is written
as a disjunction, with no idea of branches or MIR. -/
def atMost (a b c g ha hb hc hg : Nat) : Bool :=
  decide (a < ha) || (a == ha &&
    (decide (b < hb) || (b == hb &&
      (decide (c < hc) || (c == hc && graphAtMost g hg)))))

end PackKeyOrder

end
