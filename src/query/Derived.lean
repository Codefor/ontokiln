import crates.reasoner.src.v4.Algebra

/-! Request-local derived queries, after parsing and parameter substitution.
Template scope is fresh for each asset and disjoint from all input documents. -/
namespace RDF.Derived
open Algebra

inductive Part where
  | fixed (value : Term)
  | var (name : String)
  | fresh (label : String)

structure Template where
  s : Part
  p : Part
  o : Part

def resolve (scope : String) (i : Nat) (r : Row) : Part → Option Term
  | .fixed t => some t
  | .var n => r.lookup n
  | .fresh label => some (.resource (.blank scope (toString i ++ ":" ++ label)))

def statement (s p o : Option Term) : Option Triple := do
  return (← check ⟨none, ← s, ← p, ← o⟩).triple

def construct (scope : String) (patterns : List Template) (xs : Bag) : List Triple :=
  xs.zipIdx.flatMap fun (r, i) =>
    let value := resolve scope i r
    patterns.filterMap fun t => statement (value t.s) (value t.p) (value t.o)

def fromSelect (columns : List String) (xs : Bag) : Option (List Triple) := do
  guard (["s", "p", "o"].all columns.contains)
  xs.mapM fun row => statement (row.lookup "s") (row.lookup "p") (row.lookup "o")

abbrev Asset := Data → Option (List Triple)

/-- A parsed BGP with an initial bag and projection. A missing template means
SELECT s/p/o. A present template can use constants and projected variables,
but cannot allocate new blank nodes whose identities depend on row order. -/
structure Query where
  patterns : List Pattern
  initial : Bag
  columns : List String
  unique : Bool
  template : Option (List (Slot × Slot × Slot))

def part : Slot → Part
  | .var n => .var n
  | .fixed t => .fixed t

def output (q : Query) (rows : Bag) : Option (List Triple) :=
  match q.template with
  | none => fromSelect q.columns rows
  | some ts => some (construct "" (ts.map fun (s,p,o) => ⟨part s, part p, part o⟩) rows)

def asset (q : Query) : Asset := fun d =>
  output q (select (bgp d q.patterns q.initial) q.columns q.unique)

structure Limits where
  rows : Nat
  facts : Nat

/-- Engine policy for one more result. Count the whole candidate set,
independently of how the implementation represents or updates it. -/
inductive Charge where
  | overflow
  | rows
  | facts
  | accept (count : Nat) (emit : Bool)
  deriving DecidableEq

def charge (cap : Limits) (visited : Nat) (prior : List Triple) (x : Triple) : Charge :=
  if visited + 1 ≥ 2^64 then .overflow
  else if visited + 1 > cap.rows then .rows
  else if (distinct (x :: prior)).length > cap.facts then .facts
  else .accept (visited + 1) (decide (x ∉ prior))

def steps (seed closed : List Quad) (v : View) : List Triple → List Asset → Option (List Triple)
  | prior, [] => some prior
  | prior, f :: rest => do
    let rows ← f (data seed closed v prior)
    steps seed closed v (prior ++ rows) rest

/-- Reference checks final cardinalities. Both counts are monotone and any
error rejects the entire request, so no successful prefix escapes. -/
def request (seed closed : List Quad) (v : View) (assets : List Asset) (cap : Limits) :=
  if assets.length > 32 then none else
  (steps seed closed v [] assets).bind fun rows =>
    if rows.length ≤ cap.rows ∧ (distinct rows).length ≤ cap.facts then
      some (data seed closed v rows) else none

theorem request_exact (seed closed : List Quad) (v : View) (assets : List Asset)
    (cap : Limits) (out : Data) :
    request seed closed v assets cap = some out ↔
      assets.length ≤ 32 ∧ ∃ rows, steps seed closed v [] assets = some rows ∧
        rows.length ≤ cap.rows ∧ (distinct rows).length ≤ cap.facts ∧
        data seed closed v rows = out := by
  unfold request
  split
  · simp_all; omega
  · rename_i h
    simp only [Option.bind_eq_some_iff]
    constructor
    · rintro ⟨r, hr, he⟩
      split at he
      · rename_i bounds
        exact ⟨by omega, r, hr, bounds.1, bounds.2, Option.some.inj he⟩
      · contradiction
    · rintro ⟨_, r, hr, a, b, eq⟩
      exact ⟨r, hr, by simp [a, b, eq]⟩

theorem isolation (seed closed : List Quad) (v : View) (assets : List Asset)
    (cap : Limits) (out : Data) (ok : request seed closed v assets cap = some out) :
    out.named = (data seed closed v).named ∧ ∀ t ∈ unionGraph seed closed v, t ∈ out.graph := by
  obtain ⟨_, r, _, _, _, rfl⟩ := (request_exact _ _ _ _ _ _).mp ok
  exact ⟨rfl, by simp [data]; grind⟩

/-- A failing row rejects the bag independently of its enumeration. -/
theorem map_perm {α β : Type} (f : α → Option β) {xs ys : List α} (p : xs.Perm ys) :
    Option.Rel List.Perm (xs.mapM f) (ys.mapM f) := by
  induction p with
  | nil => exact .some .nil
  | @cons x xs ys _ ih =>
    rw [List.mapM_cons,List.mapM_cons]
    cases f x with
    | none => exact .none
    | some y =>
      generalize List.mapM f xs = a at ih ⊢
      generalize List.mapM f ys = b at ih ⊢
      cases ih with
      | none => exact .none
      | some h => exact .some (.cons y h)
  | swap x y xs =>
    simp only [List.mapM_cons]
    cases f x <;> cases f y <;> cases xs.mapM f <;> first | exact .none | exact .some (.swap _ _ _)
  | @trans xs ys zs _ _ left right =>
    generalize List.mapM f xs = a at left ⊢
    generalize List.mapM f ys = b at left right
    generalize List.mapM f zs = c at right ⊢
    cases left with
    | none => cases right; exact .none
    | some h => cases right with | some k => exact .some (h.trans k)

end RDF.Derived
