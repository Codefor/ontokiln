import Std

/-! Independent cost contract. A probe reads one physical key. A scan visits one
candidate (even if filtered). Neither counter measures time or output rows. -/
namespace Cost

/-- Number of times a nonempty search interval must be halved, rounding up. -/
def height (n : Nat) := if n ≤ 1 then 0 else (n - 1).log2 + 1
def boundProbes (n : Nat) := if n = 0 then 0 else height n + 1

/-- No leading index key means no positioning and a full candidate interval. -/
def work (keyed : Bool) (n k : Nat) :=
  if keyed then 2 * boundProbes n + k else n

/-- Pack v4 checksummed body only. Inputs count distinct terms, physical
quads, source references, dictionary bytes and serialized metadata bytes. -/
def body (t q r d m : Nat) :=
  56 + 8*t + 36*q + (q+7)/8 + 4*r + d + m

/-- Each paged buffer has at most one partly filled segment. Charge the
first (flat) segment at the same logical granularity as the others. -/
def segments (n : Nat) := (n + 511) / 512
def slots (n : Nat) := segments n * 512

/-- Row payload and at most two index arrays in a controlled sort.
Widths are in bytes. This excludes allocator overhead and Vec growth. -/
def sortBytes (n rowWidth wordWidth : Nat) :=
  slots n * (rowWidth + 2 * wordWidth)

/-- The event stream includes cleanup even after an observed stop. A release
must name entries actually held. 'none' detects an invalid release trace. -/
inductive Event where
  | retain
  | release (count : Nat)
  | stop

structure Ledger where
  live : Nat
  peak : Nat
  stopped : Bool
  deriving DecidableEq, Repr

def empty : Ledger := ⟨0, 0, false⟩

def step (cap : Nat) (s : Ledger) : Event → Option Ledger
  | .retain =>
    if s.stopped || s.live + 1 > cap then some { s with stopped := true }
    else some ⟨s.live + 1, max s.peak (s.live + 1), false⟩
  | .release n =>
    if n ≤ s.live then some { s with live := s.live - n } else none
  | .stop => some { s with stopped := true }

def run (cap : Nat) (events : List Event) := events.foldlM (step cap) empty

def Valid (cap : Nat) (s : Ledger) := s.live ≤ s.peak ∧ s.peak ≤ cap

/-- Logical temporary payload in the file adapter. T/D/M are dictionary
entries, UTF-8 bytes, and raw metadata. Q counts quads. Excludes the
destination columns, RDF validation, fixed-size scalars and library state. -/
def window : Nat := 65536
def saveScratch (t d m : Nat) := 8*(t+1) + d + m + window
def loadScratch (t q d m : Nat) := saveScratch t d m + (q + 7) / 8

/-- Body bytes are delivered in order. No gap or duplicate may pass. -/
def sliceSize (left : Nat) := min window left
def admitStream (sameCounts sameBody exactEnd : Bool) :=
  sameCounts && sameBody && exactEnd

end Cost
