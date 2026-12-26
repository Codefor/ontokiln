/-! Individual API decisions with independent, positive and negative examples.
The IO boundary is a sequence of read observations. Indices, counts and
decoded term IDs below are mathematical naturals within the Rust representation. -/
namespace ContractDecisions

def profiles : List String := ["no-rules-v1", "datalog-v1", "rdfs-supported-v1",
  "rdfs-property-chain-v1"]

def validDocument (key : String) (used : List String) :=
  decide (key ≠ "" ∧ key ∉ used)

def selected (objectMatch typeMatch : Bool) :=
  decide (objectMatch = true ∧ typeMatch = true)

/-- The digest and decoder must observe exactly the same file contents.
In particular, an intervening replacement cannot affect just one field. -/
def inspect {Bytes Pack Hash : Type} (decode : Bytes → Option Pack) (digest : Bytes → Hash)
    (first : Bytes) : Option (Pack × Hash) :=
  (decode first).map fun pack => (pack, digest first)

def inventory (bytes digits : Nat) (lowerHex : Bool) :=
  decide (0 < bytes ∧ digits = 64 ∧ lowerHex = true)

def localRead (isSelect isAsk dataset external : Bool) :=
  decide ((isSelect = true ∨ isAsk = true) ∧ dataset = false ∧ external = false)

def acceptsTable (width distinct : Nat) (unique : Bool) (rows : List Nat) :=
  decide (width > 0 ∧ distinct = width ∧ unique = true) && rows.all (· == width)

/-- The input predicate is reserved even for an already present fact. -/
def allowDerived (reserved : Option Nat) (predicate : Nat) :=
  decide (reserved ≠ some predicate)

def followSibling (isDisjoint enabled : Bool) :=
  decide (isDisjoint = true ∧ enabled = true)

/-- The compact JSON UTF-8 bytes determine the stable violation order. -/
def violationOrder (left right : List UInt8) : Ordering :=
  compare left right

def sameEdge (s p o subject predicate object : Nat) :=
  decide (s = subject ∧ p = predicate ∧ o = object)

def overBudget (used limit : Nat) := decide (used + 1 > limit)

def allUsed (n : Nat) (used : List Nat) :=
  (List.range (n - 1)).all fun i => decide (i ∈ used)

def worldBudget (previous choices cap : Nat) :=
  decide (previous * choices ≤ cap ∧ previous * choices ≤ 4096)

def reusable (sameId sameFormat sameDigest sameBase : Bool) :=
  decide (sameId = true ∧ sameFormat = true ∧ sameDigest = true ∧ sameBase = true)

def removalCount (before after : Nat) := before - after

def oneListEdge (count : Nat) := decide (count = 1)

def visitPair (selectedSubject member : Bool) := selectedSubject || member

def firstFailure (old : Option Nat) (event : Nat) := old.or (some event)

def consistent (original matchesDigest : Bool) := original || matchesDigest

def domainOK (items distinct : Nat) := decide (items ≠ 0 ∧ items = distinct)

def lostFact (beforeFlag afterFlag : Option Bool) := beforeFlag.isSome && afterFlag.isNone

end ContractDecisions
