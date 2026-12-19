import Std

/-! Caller contract for a successful finite scenario. The query semantics is a
parameter, never inferred from the summary. Worlds have canonical key order.
A row is an opaque, canonical binding. ASK uses a singleton "true" or no rows. -/
namespace Scenario

abbrev World := List (String × String)
abbrev Row := String
abbrev Answers := List (World × List Row)

structure Axis where
  name : String
  domain : List String
  known : Option String := none

structure Problem where
  axes : List Axis
  answer : World → List Row
  isAsk : Bool

structure Witness where
  key : String
  left : Nat
  right : Nat

structure Claim where
  row : Row
  lo : Nat
  hi : Nat
  certain : Bool
  witnesses : List Witness

inductive Verdict where
  | always | never | mixed
  deriving DecidableEq

structure Report where
  alternatives : Answers
  rows : List Claim
  unknown : List String
  affects : List String
  ask : Option Verdict

/-- Membership in the input product, without reference to a search procedure. -/
def Legal : List Axis → World → Prop
  | [], [] => True
  | a :: more, (k, v) :: rest =>
    k = a.name ∧ v ∈ a.domain ∧ (a.known = none ∨ a.known = some v) ∧ Legal more rest
  | _, _ => False

def Exact {α} (xs : List α) (property : α → Prop) : Prop :=
  xs.Nodup ∧ ∀ x, x ∈ xs ↔ property x

def Occurs (p : Problem) (r : Row) : Prop :=
  ∃ w, Legal p.axes w ∧ r ∈ p.answer w

def Unknown (p : Problem) (k : String) : Prop :=
  ∃ a ∈ p.axes, a.known = none ∧ a.name = k

abbrev Only (k : String) (w v : World) : Prop :=
  w ≠ v ∧ w.filter (·.1 != k) = v.filter (·.1 != k)

def Sensitive (p : Problem) (r : Row) (k : String) : Prop :=
  Unknown p k ∧ ∃ w, Legal p.axes w ∧ ∃ v, Legal p.axes v ∧
    Only k w v ∧ (p.answer w).count r ≠ (p.answer v).count r

/-- The actual two indices supplied to the user must exhibit the change. -/
def Exhibits (alts : Answers) (r : Row) (e : Witness) : Prop :=
  ∃ a b, alts[e.left]? = some a ∧ alts[e.right]? = some b ∧
    Only e.key a.1 b.1 ∧ a.2.count r ≠ b.2.count r

def CorrectRow (p : Problem) (alts : Answers) (c : Claim) : Prop :=
  (∀ w, Legal p.axes w → c.lo ≤ (p.answer w).count c.row ∧
    (p.answer w).count c.row ≤ c.hi) ∧
  (∃ w, Legal p.axes w ∧ (p.answer w).count c.row = c.lo) ∧
  (∃ w, Legal p.axes w ∧ (p.answer w).count c.row = c.hi) ∧
  (c.certain = true ↔ ∀ w, Legal p.axes w → c.row ∈ p.answer w) ∧
  Exact (c.witnesses.map Witness.key) (Sensitive p c.row) ∧
  ∀ e ∈ c.witnesses, Exhibits alts c.row e

def CorrectAsk (p : Problem) (result : Option Verdict) : Prop :=
  if p.isAsk then
    match result with
    | none => False
    | some .always => ∀ w, Legal p.axes w → "true" ∈ p.answer w
    | some .never => ∀ w, Legal p.axes w → "true" ∉ p.answer w
    | some .mixed => (∃ w, Legal p.axes w ∧ "true" ∈ p.answer w) ∧
                     (∃ w, Legal p.axes w ∧ "true" ∉ p.answer w)
  else result = none

/-- Whole answer, including omissions. No assumption about the producer's order,
choice of witnesses, grouping algorithm or even how many worlds it visited. -/
def Correct (p : Problem) (out : Report) : Prop :=
  out.alternatives ≠ [] ∧
  Exact (out.alternatives.map Prod.fst) (Legal p.axes) ∧
  (∀ a ∈ out.alternatives, ∀ r, a.2.count r = (p.answer a.1).count r) ∧
  Exact (out.rows.map Claim.row) (Occurs p) ∧
  (∀ c ∈ out.rows, CorrectRow p out.alternatives c) ∧
  Exact out.unknown (Unknown p) ∧
  Exact out.affects (fun k => ∃ r, Occurs p r ∧ Sensitive p r k) ∧
  CorrectAsk p out.ask

end Scenario
