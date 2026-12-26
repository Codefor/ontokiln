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

/-- A complete payload fits iff it has at most the published byte allowance. -/
def outputFits (bytes limit : Nat) : Bool := decide (bytes ≤ limit)

/-- Before installation, both preparation and the final check must pass.
Directory sync affects durability after that installation. -/
def savePublication (ready live installed durable : Bool) : Bool × Bool :=
  let visible := ready && live && installed
  (visible, visible && durable)

/-- The domain of a validated physical Pack quad. The default graph is
reserved and is not required to name a dictionary entry. -/
def packQuad (terms defaultGraph : Nat) (q : Nat × Nat × Nat × Nat) : Prop :=
  let (g, s, p, o) := q
  s < terms ∧ p < terms ∧ o < terms ∧ (g = defaultGraph ∨ g < terms)

/-- Accept a candidate exactly when it is absent from the bucket. Keep the
discovery order in the append-only arena, independently of bucket order. -/
def unseenHead (key : Nat) (bucket : List Nat) : Bool := decide (key ∉ bucket)

/-- The newest head is visited once. A replacement search has at most one
probe per bit of the packed row address. -/
def headSearchPays (suffix : Nat) : Bool := decide (1 + 32 ≤ suffix)

/-- A sampled prefix may continue through a middle interval only when it
contains one physical witness. Empty or wider intervals have different weights. -/
def oneWitness (physical : Nat) : Bool := decide (physical = 1)

/-- A body atom can receive a derived row only if both heads can bind the
same value in each coordinate. An unbound coordinate supplies no restriction. -/
def sharedCoordinate (head body : Option Nat) : Prop :=
  ∃ id, (head = none ∨ head = some id) ∧ (body = none ∨ body = some id)

/-- A later grounding cannot widen the relation seen during preparation. -/
def refinedInterval (base bound : List Nat) : Prop :=
  ∀ key ∈ bound, key ∈ base

/-- A ground row must agree with every fixed cell. -/
def fitsCoordinate (pattern : Option Nat) (key : Nat) : Prop :=
  pattern = none ∨ pattern = some key

/-- A head lookup can visit any physical graph sharing the fixed SPO
coordinates, including rows later rejected by graph or visibility. -/
def headPackMayRead (s p o : Option Nat) (row : Nat × Nat × Nat × Nat) : Prop :=
  fitsCoordinate s row.2.1 ∧ fitsCoordinate p row.2.2.1 ∧ fitsCoordinate o row.2.2.2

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

/-- Each flag is the write-failure state after one word. Visit the successful
prefix and the word that finds the first failure, if present. -/
def columnVisits (failed : Bool) (writes : List Bool) : Nat :=
  if failed then 0 else min writes.length ((writes.takeWhile (!·)).length + 1)

/-- Body bytes are delivered in order. No gap or duplicate may pass. -/
def sliceSize (left : Nat) := min window left
def admitStream (sameCounts sameBody exactEnd : Bool) :=
  sameCounts && sameBody && exactEnd

/-- Fixed predicates. Dense programs borrow the full relation instead
of making a filtered copy. This quantity excludes the original input. -/
def seedRows (n hits : Nat) := if 2*hits ≤ n then hits else 0

/-- K5. Logical order slots retained after consuming n-left rows. -/
def orderSlots (n left : Nat) :=
  if left ≤ n / 4 then n / 4 else if left ≤ n / 2 then n / 2 else n

/-- Sorted occurrences, emitted columns and flat provenance. Include the
initial offset. Count both the source and the copied document references. -/
def compactLimit (n refs offsets : Nat) := 33*n + 8*refs + 8*offsets + 8

/-- Distinct physical rows and their three permutations, after compaction. -/
def indexedBytes (rows refs : Nat) := 36*rows + (rows+7)/8 + 4*refs + 8

/-- K6. Both passes must cover the decoded body. The shared digest
domain is the entire file with a manifest, the body otherwise. -/
def sameInput (manifest bodyOK fileOK : Bool) :=
  if manifest then fileOK else bodyOK

/-- Input bytes to the digest operations on a valid file, excluding
finalization. Only the full-file domain includes the retained header. -/
def hashWork (manifest : Bool) (bytes : Nat) :=
  3 * bytes + (if manifest then 104 else 52)

/-- K7. None means a variable predicate. Only a fixed predicate with an
empty delta bucket permits pruning, including for non-leading pivots. -/
def tryPivot (bucket : Option Nat) : Bool := bucket != some 0

/-- A width bounds the number of physical candidates per incoming binding
at this position. Charge every visited prefix, including rejected rows. -/
def visits : List Nat → Nat
  | [] => 0
  | w :: ws => w + w * visits ws

/-- Complete bindings before terminal filters and output deduplication. -/
def leaves : List Nat → Nat
  | [] => 1
  | w :: ws => w * leaves ws

/-- One width vector per pivot of each rule. The optional bucket controls
whether its DFS is entered. This counts candidates, not bucket lookups. -/
def roundVisits (plan : List (Option Nat × List Nat)) :=
  (plan.map fun (b, ws) => if tryPivot b then visits ws else 0).sum

/-- Count facts absent from the prior relation. The output set is represented
by a list without duplicates. The final empty delta is still a round. -/
def newFacts {α : Type} [DecidableEq α] (known output : List α) :=
  output.filter (fun q => decide (q ∉ known))

def roundsLimit (hasRules : Bool) (inferred : Nat) :=
  if hasRules then inferred + 1 else 0

/-- K8. Candidate selection observes the environment *before* matching
this atom. The predicate index also serves the delta membership guard.
Graph affects bindings, but is not a component of any of these keys. -/
structure BoundKeys where
  subject : Bool
  predicate : Bool
  object : Bool
  deriving DecidableEq, Repr

inductive ExtraIndex where
  | subject | subjectPredicate | predicateObject
  deriving DecidableEq, Repr

/-- Which secondary index, if any, has priority for this input? -/
def demand (b : BoundKeys) : Option ExtraIndex :=
  match b.subject, b.predicate, b.object with
  | true,  true,  _    => some .subjectPredicate
  | false, true,  true => some .predicateObject
  | true,  false, _    => some .subject
  | _,     _,     _    => none

def needed (inputs : List BoundKeys) (key : ExtraIndex) :=
  inputs.any fun input => demand input == some key

/-- Row IDs in postings only. Include the predicate index for every
relation. A seed row is inserted once. An inference enters two relations. -/
def postings (inputs : List BoundKeys) :=
  1 + (needed inputs .subject).toNat + (needed inputs .subjectPredicate).toNat +
    (needed inputs .predicateObject).toNat

def indexWrites (inputs : List BoundKeys) (seed inferred : Nat) :=
  postings inputs * (seed + 2 * inferred)

def indexPayload (inputs : List BoundKeys) (wordBytes full delta : Nat) :=
  wordBytes * (postings inputs * (full + delta))

/-- K9. Two stable distributions use one shared array of u32 cursors.
Limit scratch to half a byte per physical row, including the equality case. -/
def useBuckets (rows terms : Nat) : Bool := decide (0 < terms ∧ 8 * terms ≤ rows)

def cursorBytes (rows terms : Nat) :=
  if useBuckets rows terms then 4 * terms else 0

/-- Row visits plus table initialization/reset and exclusive prefix steps.
The three output permutations and any comparison sort are separate. -/
def bucketWork (rows terms : Nat) :=
  if useBuckets rows terms then 4 * rows + 4 * terms else 0

/-- Independent destination of a row with key k. The first count ranges over
the whole input, the second only over the strictly preceding rows. -/
def destination (keys seen : List Nat) (k : Nat) :=
  (keys.filter (· < k)).length + (seen.filter (· == k)).length

/-- Stable reference order. Ties retain the complete prior order,
including the graph as the last tie-breaker. -/
def distribute {α : Type} (digit : α → Nat) (terms : Nat) (xs : List α) :=
  (List.range terms).flatMap fun k => xs.filter (fun x => digit x == k)

def indexByte (key byte : Nat) := key / 256 ^ byte % 256

def indexSpanFits (distance rows : Nat) : Bool := decide (4 * (distance + 1) ≤ rows)

structure QuadKey where
  g : Nat
  s : Nat
  p : Nat
  o : Nat
  deriving DecidableEq, Repr

def before (a b c g x y z h : Nat) : Prop :=
  a < x ∨ (a = x ∧ (b < y ∨ (b = y ∧ (c < z ∨ (c = z ∧ g < h)))))

def spo (q r : QuadKey) := before q.s q.p q.o q.g r.s r.p r.o r.g
def osp (q r : QuadKey) := before q.o q.s q.p q.g r.o r.s r.p r.g
def pos (q r : QuadKey) := before q.p q.o q.s q.g r.p r.o r.s r.g

def physicalOrder (q r : QuadKey) := before q.g q.s q.p q.o r.g r.s r.p r.o

def spoGraphRuns (count : Nat) : Bool := decide (count ≤ 64)

def spoHistogramFits (rows terms : Nat) : Bool := decide (0 < terms ∧ 4 * terms ≤ rows)

def spoTakeHead (position endOfRun : Nat) : Option Nat :=
  if position + 1 = endOfRun then none else some (position + 1)

/-! K10. A lane is the subject or predicate sequence of ONE parser
attempt. Natural numbers name complete RDF terms, not hashes. The width
function returns the UTF-8 length of an IRI, zero for all other terms. -/
def shortIri (n : Nat) : Bool := decide (1 ≤ n ∧ n ≤ 128)

/-- Count runs after dropping uncacheable terms. Bypasses cost one lookup
each but do not break the run in the remaining subsequence. -/
def runsFrom : Option Nat → List Nat → Nat
  | _, [] => 0
  | prev, x :: xs => (if prev = some x then 0 else 1) + runsFrom (some x) xs

def laneCalls (width : Nat → Nat) (prev : Option Nat) (xs : List Nat) :=
  (xs.filter fun k => !shortIri (width k)).length +
  runsFrom prev (xs.filter fun k => shortIri (width k))

/-- Objects always use the dictionary. Only non-default graphs do. -/
def sourceCalls (width : Nat → Nat) (subjects predicates : List Nat) (graphs : Nat) :=
  subjects.length + graphs + laneCalls width none subjects + laneCalls width none predicates

/-- Two inline keys, two u32 IDs and two one-byte lengths per parse attempt.
Logical payload excludes alignment and the parser's own input and result. -/
def recentBytes (active : Nat) := 266 * active

/-- Counts calls to the row comparator, including the monotonicity test.
Interrupted work is a prefix. A monotone input needs no merge passes. -/
def comparisons (n : Nat) (fast : Bool) :=
  n - 1 + if fast then 0 else n * height n

/-- Per resource, on the attempted events reaching this meter. A finite
budget rejects the first excess event. With no budget only the *report*
saturates. Stopping for other reasons truncates the input trace. -/
def ceiling (limit : Option Nat) := limit.getD (2^64 - 1)
def charged (limit : Option Nat) (attempts : Nat) := min attempts (ceiling limit)
def denied (limit : Option Nat) (attempts : Nat) :=
  limit.any fun cap => decide (cap < attempts)

inductive Resource where
  | requests | scans | plan | joins | paths | sorts
  deriving DecidableEq, Repr

/-- Marginal contribution of a disjoint stage to the cumulative report. -/
def contribution (limit : Option Nat) (prior extra : Nat) :=
  min extra (ceiling limit - prior)

/-- A malformed release fails closed. Outstanding rows still have owners
and may be returned after the stop. Final delivery requires zero debt. -/
def guarded (cap : Nat) (s : Ledger) (e : Event) : Ledger :=
  (step cap s e).getD { s with stopped := true }
def publishable (s : Ledger) : Bool := !s.stopped && s.live == 0

/-- One physical index shared by readers. Each reader may hold several
paged sorts concurrently. Width includes only the supplied row payload. -/
def readerBytes (row word : Nat) (sorts : List Nat) :=
  (sorts.map fun n => sortBytes n row word).sum
def residentBytes (q refs row word : Nat) (readers : List (List Nat)) :=
  indexedBytes q refs + (readers.map (readerBytes row word)).sum

/-- A heterogeneous schedule of keyed intervals and controlled sorts.
Keep the units separate. Probe/visit and comparator costs need not agree. -/
def requestWork (q : Nat) (ranges sorts : List Nat) :=
  (ranges.length * (2 * boundProbes q) + ranges.sum,
   (sorts.map fun n => comparisons n false).sum)

/-- A hash collision or incompatible binding is none. Payload IDs denote
complete solutions, so two equal IDs must both survive. The existing
iterator popped a stack of matches for each probe. An unconditional
left join emits the probe itself only if the whole bucket had no match. -/
def hashRows (outer : Bool) (probe : Nat) (bucket : List (Option Nat)) :=
  let matchesInOrder := (bucket.filterMap id).reverse
  if outer && matchesInOrder.isEmpty then [probe] else matchesInOrder

/-- Inspect just enough of the bucket, from the end, to satisfy the
consumer. A missing match requires exhaustion even for a left join. -/
def enough (bucket : List (Option Nat)) (want checked : Nat) : Prop :=
  bucket.length ≤ checked ∨ want ≤ ((bucket.reverse.take checked).filterMap id).length

instance (bucket : List (Option Nat)) (want checked : Nat) :
    Decidable (enough bucket want checked) := by unfold enough; infer_instance

/-- K15. One physical interval per incoming binding. Endpoints use K1.
The estimate is conditional on the supplied fanout, never an admission token. -/
def seekBatch (n parents width : Nat) := parents * work true n width
/-- Bucket heads, links and graph/subject/predicate/object IDs. -/
def hashPayload (rows : Nat) := 4 * (rows + rows + 4 * rows)

/-- K16. A denied charge has no successor and cannot deliver a prefix. -/
def reserve (cap used increment : Nat) : Option Nat :=
  if used + increment ≤ cap then some (used + increment) else none

def reserveAll (cap used : Nat) (charges : List Nat) :=
  charges.foldlM (reserve cap) used

/-- K17. Lower predicted work wins among feasible alternatives.
The streaming plan wins ties. No plan is allowed if both fail. -/
def choosePlan (stream hash : Bool) (a b : Nat) : Option Bool :=
  if stream then some (hash && decide (b < a))
  else if hash then some true else none

def preferSeek (seek scan : Nat) := decide (seek < scan)

/-- Each emitted quad uses four IDs and one collision link. A successful
nonempty round appends at least one row. Include the final empty round. -/
def frontierLimit (freeBytes : Nat) := roundsLimit true (freeBytes / 20)

/-- Each later pass has a nonempty, disjoint slice of accepted heads.
Measure the selected pivot once per frontier row and per incoming binding. -/
def perPivot (parents : Nat) (frontiers : List Nat) : Nat :=
  (frontiers.map (fun width => width * parents)).sum

def pivotRounds (frontiers : List Nat) : Nat :=
  (frontiers.filter (fun width => width != 0)).length

/-- A pivot with one variable supplies one key for its physical row.
The second input must read that key through a physical index coordinate. -/
def sharedPivotKey (variables keys : List Nat) : Bool :=
  match variables with
  | [] => false
  | slot :: rest => rest.all (· == slot) && keys.contains slot

def pivotRow (fixed : List (Option Nat)) (key : Nat) : List Nat :=
  fixed.map (·.getD key)

/-- The same physical row may be read once per matching invocation. The
row list contains the immutable interval before applying the join key. -/
def keyedVisits (keys rows : List Nat) : Nat :=
  (rows.map (fun row => (keys.filter (· == row)).length)).sum

/-- Replacing unbound head cells by the lowest term ID retains any
possibility of membership. Fixed graph IDs retain the default sentinel. -/
def headMinimum (fixed : Option Nat) : Nat := fixed.getD 0

/-- Each rule-head attempt can retain at most one fact. Before attempt
`n` (zero-based), only earlier attempts can have created a row to probe.
The lease also limits the number of retained rows. -/
def headVisitBudget (capacity : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => headVisitBudget capacity n + min n capacity

def boundedHeadVisits (capacity : Nat) : Nat → List Nat → Prop
  | _, [] => True
  | prior, visits :: rest =>
      visits ≤ min prior capacity ∧ boundedHeadVisits capacity (prior + 1) rest

/-- The maximum work admitted by one dense index traversal checkpoint. -/
def indexWindowEnd (start rows : Nat) := min (start + 4096) rows

/-- No next phase is started after a rejection. -/
def continueIndex (complete live : Bool) := complete && live

/-- Frontier ends are successive indices in the append-only head arena. -/
def frontierWidths (start : Nat) : List Nat → List Nat
  | [] => []
  | stop :: rest => (stop - start) :: frontierWidths stop rest

def boundedFrontierEnds (capacity start : Nat) : List Nat → Prop
  | [] => start ≤ capacity
  | stop :: rest => start ≤ stop ∧ boundedFrontierEnds capacity stop rest

/-- K18. Each incoming binding contributes its entire bag of compatible
solutions or a single unextended binding. Projection and slicing follow. -/
def leftBag (probe : Nat) (matchesFound : List Nat) :=
  if matchesFound.isEmpty then [probe] else matchesFound

def leftCeiling (parents width : Nat) := parents * max 1 width

/-- K19. A projected unbound cell is a real key. Counting a variable
ignores absent values. A seen key never consumes a slice position. -/
def keepDistinct (count present seen : Bool) :=
  if seen then false else if count then present else true

def seenWords (terms : Nat) := (terms + 1 + 31) / 32
def linkedWords (columns : Nat) := columns + 1
def useBits (dense sparse : Nat) := decide (dense ≤ sparse)

/-- Only feasible prices enter this minimum. No feasible plan means denial. -/
def cheaper : Option Nat → Option Nat → Option Nat
  | none, other => other
  | first, none => first
  | some a, some b => some (min a b)

/-- K20. An error is neither true nor false. False dominates AND and
true dominates OR. A FILTER passes only true. -/
def filterAnd : Option Bool → Option Bool → Option Bool
  | some false, _ | _, some false => some false
  | some true, some true => some true
  | _, _ => none

def filterOr : Option Bool → Option Bool → Option Bool
  | some true, _ | _, some true => some true
  | some false, some false => some false
  | _, _ => none

def retainFilter (result : Option Bool) := result.getD false

def checkedExtension (left : Nat) (right : List (Nat × Option Bool)) :=
  leftBag left ((right.filter (fun row => retainFilter row.2)).map Prod.fst)

def evalCost (instructions mappings : Nat) := instructions * mappings

/-- K21. Divide a physical prefix interval into 32 equal strata and
probe the midpoint of each. Retain the old estimate as a lower limit
on the quote, not on the true fanout. -/
def midpoint (width i : Nat) := (i * width + width / 2) / 32
def sampledMean (sum : Nat) := (sum + 31) / 32
def calibrated (prior sum : Nat) := max prior (sampledMean sum)

/-- Expected continuations for a nonempty right interval. A sample with
no observed hits is not proof of emptiness. Round the whole batch once. -/
def sampleOutput (incoming total : Nat) :=
  if incoming = 0 then 0 else max 1 (sampledMean (incoming * total))

/-- K22. Each indexed lookup needs two endpoints, even for an empty
interval. The estimated physical visits are for the batch as a whole. -/
def batchRead (depth lookups visits : Nat) := 2 * depth * lookups + visits

/-- K23. Replace one hash table by its binding access on the same
join order. Preserve every other charge and the result payload. -/
def replacedWork (total old fresh : Nat) := (total - old) + fresh
def releasedBytes (total rows : Nat) := total - hashPayload rows

/-- (work, bytes). Only affordable candidates can contribute a price. -/
def offer (limit available : Nat) (plan : Nat × Nat) : Option Nat :=
  if plan.1 ≤ limit ∧ plan.2 ≤ available then some plan.1 else none

def bestOffer (limit available : Nat) (plans : List (Nat × Nat)) : Option Nat :=
  plans.foldr (fun p rest => cheaper (offer limit available p) rest) none

/-- K24. A retry uses the same reservation and pays for both attempts.
Replacing a table must actually release space for output or the frontier. -/
def mayReplan (primary fallback need held spent quote cap : Nat) :=
  decide (fallback < primary ∧ need ≤ held ∧ spent + quote ≤ cap)

def reusePeak (first second : Nat) := max first second

def retryCharge (cap : Nat) (first second : List Nat) :=
  reserveAll cap 0 (first ++ second)

/-- K25. Each mandatory first match contributes an ordered block of
identical projections. Its size counts only rows surviving filters and
the slice. Empty blocks need no entry. Each count occupies eight bytes. -/
def projectedBag (blocks : List (List Nat × Nat)) : List (List Nat) :=
  blocks.flatMap fun (row, n) => List.replicate n row

def blockBytes (columns roots : Nat) := roots * (8 + 4 * columns)

def preferBlocks (stable : Bool) (columns roots flat : Nat) :=
  decide (stable = true ∧ blockBytes columns roots < flat)

/-- K26. After quoted plans are exhausted, a binding plan can still
attempt a grouped SELECT if its maximum payload fits the byte allowance
and the caller provided work credit. The work estimate is advisory for
this attempt. The charge trace must independently fit the original cap. -/
def mayTryBlocks (grouped : Bool) (maximum available cap : Nat) :=
  decide (grouped = true ∧ maximum ≤ available ∧ 0 < cap)

/-- K40. If no quoted plan fits, a rule's binding plan can start when
all of its scratch fits in whole arena words and its work quote fits.
Each retained fact will still need separate authorization. -/
def mayTryRuleBind (rules : Bool) (scratch available quote cap : Nat) :=
  decide (rules = true ∧ 0 < cap ∧ quote ≤ cap ∧ (scratch + 3) / 4 ≤ available / 4)

def headBucketMembers (first last heads residue : Nat) : List Nat :=
  (List.range (last + 1)).filter fun key => decide (first ≤ key ∧ key % heads = residue)

end Cost
