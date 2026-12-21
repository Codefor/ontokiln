/-! AP15 starts at two immutable, validated Pack observations. M is the
complete metadata (including ordered documents), Q the four physical IDs,
D a document ID. Neither the builder nor its correctness is assumed here:
a failed independent build has no image. -/
namespace Rebuild

structure Snapshot (M Q D : Type) where
  metadata : M
  terms : List String
  rows : List (Q × Bool × List D)
  deriving DecidableEq

variable {M Q D : Type} [DecidableEq M] [DecidableEq Q] [DecidableEq D]

/-- Independent requirement. In particular the second operand must exist,
and equality of a row includes its position, assertion bit and every source. -/
def required (candidate : Snapshot M Q D) (fresh : Option (Snapshot M Q D)) : Bool :=
  match fresh with
  | none => false
  | some full => decide (candidate.metadata = full.metadata ∧
      candidate.terms = full.terms ∧ candidate.rows = full.rows)

/- Only these operations can be emitted by the restricted Rust projection.
The error text and timing observations are not part of the decision. -/
inductive Header where
  | metadata | terms | count

inductive Column where
  | quad | asserted | sources

structure Plan where
  headers : List Header
  columns : List Column
  trimEnd : Nat
  propagate : Bool

def header (a b : Snapshot M Q D) : Header → Bool
  | .metadata => decide (a.metadata = b.metadata)
  | .terms => decide (a.terms = b.terms)
  | .count => decide (a.rows.length = b.rows.length)

def column (a b : Snapshot M Q D) (i : Nat) : Column → Bool
  | .quad => decide (a.rows[i]?.map Prod.fst = b.rows[i]?.map Prod.fst)
  | .asserted => decide (a.rows[i]?.map (·.2.1) = b.rows[i]?.map (·.2.1))
  | .sources => decide (a.rows[i]?.map (·.2.2) = b.rows[i]?.map (·.2.2))

/-- Project Result to success or refusal. The range is exclusive. All reads
are pure, so early return on the first false test agrees with List.all. -/
def check (plan : Plan) (a : Snapshot M Q D) (fresh : Option (Snapshot M Q D)) : Bool :=
  match fresh with
  | none => false
  | some b =>
    plan.headers.all (header a b) &&
    (List.range (a.rows.length - plan.trimEnd)).all fun i =>
      plan.columns.all (column a b i)

/-- At the CLI incremental branch, after rebuilding a candidate. 'ready'
means the remaining pre-save steps, including any requested recipe, succeed.
This describes reaching save, not success of the filesystem operation. -/
def reachesSave (plan : Plan) (enabled ready : Bool)
    (a : Snapshot M Q D) (fresh : Option (Snapshot M Q D)) : Bool :=
  if enabled && plan.propagate then check plan a fresh && ready else ready

end Rebuild
