import src.shacl.RdfPath
import crates.reasoner.src.v4.Algebra

/-! SHACL on a parsed, acyclic shape graph. Predicates on nodes can be
composed into property shapes. None is failure, never conformance. -/
namespace RDF.Validation
open Paths

abbrev Graph := List Triple
abbrev Shape := Graph → Term → Option Bool
abbrev Constraint := Graph → Term → List Term → Option Bool

def hasClass (g : Graph) (x c : Term) : Bool :=
  (values g x (.seq (.pred "http://www.w3.org/1999/02/22-rdf-syntax-ns#type")
    (.star (.pred "http://www.w3.org/2000/01/rdf-schema#subClassOf")))).contains c

inductive Target where
  | node (x : Term)
  | classOf (c : Term)
  | subjects (p : String)
  | objects (p : String)
  | custom (run : Graph → Option (List Term))

def targets (g : Graph) : Target → Option (List Term)
  | .node x => some [x]
  | .classOf c => some ((nodes g).filter fun x => hasClass g x c)
  | .subjects p => some (g.filterMap fun t =>
      if t.predicate = p then some (.resource t.subject) else none)
  | .objects p => some (g.filterMap fun t =>
      if t.predicate = p then some t.object else none)
  | .custom f => f g

def foci (g : Graph) (ts : List Target) (focus : Option Term) : Option (List Term) :=
  match focus with
  | some x => some [x]
  | none => (ts.mapM (targets g)).map fun ns => distinct ns.flatten

def shape (path : Option Path) (checks : List Constraint) : Shape := fun g x => do
  let vs := match path with
    | none => [x]
    | some p => values g x p
  let outcomes ← checks.mapM fun c => c g x vs
  return outcomes.all id

def every (test : Shape) : Constraint := fun g _ vs => do
  return (← vs.mapM (test g)).all id

def hasValue (v : Term) : Constraint := fun _ _ vs => some (vs.contains v)
def cardinality (lo : Nat) (hi : Option Nat := none) : Constraint := fun _ _ vs =>
  some (lo ≤ vs.length && hi.all (fun n => vs.length ≤ n))

inductive Logic where
  | conjunction | disjunction | exclusive | negation

def logical (op : Logic) (children : List Shape) : Shape := fun g x => do
  let results ← children.mapM fun child => child g x
  return match op with
    | .conjunction => results.all id
    | .disjunction => results.any id
    | .exclusive => results.count true == 1
    | .negation => results == [false]

inductive NodeKind where
  | iri | blank | literal | blankOrIri | blankOrLiteral | iriOrLiteral

def kind (k : NodeKind) : Shape := fun _ x =>
  some <| match x with
    | .resource (.iri _) => match k with
      | .iri | .blankOrIri | .iriOrLiteral => true
      | _ => false
    | .resource (.blank ..) => match k with
      | .blank | .blankOrIri | .blankOrLiteral => true
      | _ => false
    | .literal _ => match k with
      | .literal | .blankOrLiteral | .iriOrLiteral => true
      | _ => false
    | .triple .. => false

def datatype (iri : String) (wellTyped : String → Bool) : Shape := fun _ t =>
  some <| match t with
    | .literal (.typed lex d) => d == iri && wellTyped lex
    | .literal (.language _ _ dir) =>
      iri == "http://www.w3.org/1999/02/22-rdf-syntax-ns#" ++
        (if dir.isSome then "dirLangString" else "langString")
    | _ => false

def language (t : Term) : Option String := match t with
  | .literal (.language _ tag _) => some tag
  | _ => none

def memberOf (options : List Term) : Shape := fun _ v => some (options.contains v)

def text : Term → Option String
  | .resource (.iri s) | .literal (.typed s _) | .literal (.language s ..) => some s
  | _ => none

def lengthRange (minimum : Nat) (maximum : Option Nat) : Shape := fun _ v =>
  some <| (text v).any fun s => minimum ≤ s.length && maximum.all (s.length ≤ ·)

def pattern (matchesText : String → Bool) : Shape := fun _ v =>
  some ((text v).any matchesText)

/-- The comparison primitive returns none for incomparable operands.
A comparison error is a violation of the bound. -/
def bound (compareValue : Term → Term → Option Ordering)
    (lower inclusive : Bool) (limit : Term) : Shape := fun _ v =>
  some <| match compareValue v limit with
    | some .eq => inclusive
    | some .gt => lower
    | some .lt => !lower
    | none => false

def active (deactivated : Bool) (test : Shape) : Shape :=
  if deactivated then fun _ _ => some true else test

def uniqueLang : Constraint := fun _ _ vs => some (decide (vs.filterMap language).Nodup)

def languageIn (ranges : List String) : Shape := fun _ t =>
  some <| (language t).any fun tag => ranges.any fun r =>
    r == "*" || tag == r.toLower || tag.startsWith (r.toLower ++ "-")

def closed (allowed ignored : List String) : Shape := fun g x =>
  some <| g.all fun t => x != .resource t.subject || (allowed ++ ignored).contains t.predicate

def compareSets (p : String) (disjoint : Bool) : Constraint := fun g x vs =>
  let other := values g x (.pred p)
  some <| if disjoint then vs.all (fun t => !(other.contains t))
    else vs.all other.contains && other.all vs.contains

def compareAll (p : String) (le : Term → Term → Bool) : Constraint := fun g x vs =>
  some <| vs.all fun a => (values g x (.pred p)).all (le a)

/-- SHACL §4.7.3. Collect the qualified value shapes of all properties
of every parent, then exclude the current *value shape*, by identity. -/
def siblings (child : Term) (disjoint : Bool) (allChildren : List Term) :=
  if disjoint then distinct (allChildren.filter (· != child)) else []

/-- SHACL §4.7.3. A match does not mask a later conformance failure. -/
def qualifies {α : Type} (passed : Bool) (other : List α) (test : α → Option Bool) :
    Option Bool := do
  let results ← other.mapM test
  return passed && !(results.any id)

/-- SHACL §4.7.3, on a parsed shapes graph. Follow every incoming
sh:property, then sh:property/sh:qualifiedValueShape from each parent.
The current child and the disjoint flag are already resolved. Only
membership and uniqueness are specified, not the traversal order. -/
def graphSiblings (g : Graph) (prop child : Term) (disjoint : Bool) : List Term :=
  let property := Path.pred "http://www.w3.org/ns/shacl#property"
  let qualifiedShape := Path.pred "http://www.w3.org/ns/shacl#qualifiedValueShape"
  siblings child disjoint (values g prop (.seq (.inverse property) (.seq property qualifiedShape)))

/-- Engine convention. The sibling set is visited in ascending order of
the stored term spelling, not parent traversal order or the display label.
The caller supplies the same key as the Rust string index. -/
def orderedSiblings (key : Term → String) (g : Graph) (prop child : Term)
    (disjoint : Bool) : List Term :=
  (graphSiblings g prop child disjoint).mergeSort fun x y => decide (key x ≤ key y)

theorem siblings_exact (child other : Term) (disjoint : Bool) (allChildren : List Term) :
    other ∈ siblings child disjoint allChildren ↔
      disjoint ∧ other ∈ allChildren ∧ other ≠ child := by
  cases disjoint <;> simp [siblings]

theorem graphSiblings_off (g : Graph) (prop child : Term) :
    graphSiblings g prop child false = [] := rfl

theorem graphSiblings_exact (g : Graph) (prop child : Term) (disjoint : Bool) :
    (graphSiblings g prop child disjoint).Nodup ∧
    ∀ other, other ∈ graphSiblings g prop child disjoint ↔
      disjoint ∧ other ≠ child ∧ ∃ parent sibling,
        ⟨parent,"http://www.w3.org/ns/shacl#property",prop⟩ ∈ g ∧
        ⟨parent,"http://www.w3.org/ns/shacl#property",.resource sibling⟩ ∈ g ∧
        ⟨sibling,"http://www.w3.org/ns/shacl#qualifiedValueShape",other⟩ ∈ g := by
  constructor
  · cases disjoint
    · exact List.nodup_nil
    · exact distinct_nodup _
  intro other
  have hv : nodes g ⊆ distinct (prop :: nodes g) := fun t ht => by simp [ht]
  unfold graphSiblings
  dsimp only
  rw [siblings_exact, (values_exact _ _ _ _).2, edges_exact _ _ hv]
  simp only [denotes, predicate]
  constructor
  · rintro ⟨on,⟨_,⟨p,rfl,hp⟩,_,⟨p',eq,hq⟩,q,rfl,hr⟩,ne⟩
    cases eq
    exact ⟨on,ne,p,q,hp,hq,hr⟩
  · rintro ⟨on,ne,p,q,hp,hq,hr⟩
    exact ⟨on,⟨_,⟨p,rfl,hp⟩,_,⟨p,rfl,hq⟩,q,rfl,hr⟩,ne⟩

theorem orderedSiblings_exact (key : Term → String) (g : Graph) (prop child : Term)
    (disjoint : Bool) :
    let xs := orderedSiblings key g prop child disjoint
    xs.Nodup ∧ xs.Pairwise (fun a b => key a ≤ key b) ∧
      ∀ t, t ∈ xs ↔ t ∈ graphSiblings g prop child disjoint := by
  let cmp := fun x y => decide (key x ≤ key y)
  have perm := List.mergeSort_perm (graphSiblings g prop child disjoint) cmp
  refine ⟨perm.nodup_iff.mpr (graphSiblings_exact g prop child disjoint).1, ?_,
    fun _ => perm.mem_iff⟩
  have sorted := List.pairwise_mergeSort (le := cmp)
    (fun _ _ _ i j => decide_eq_true (Std.le_trans (of_decide_eq_true i) (of_decide_eq_true j)))
    (fun a b => by simp [cmp,Std.le_total]) (graphSiblings g prop child disjoint)
  simpa only [orderedSiblings,cmp,decide_eq_true_eq] using sorted

/-- A different enumeration with the same members, no duplicates and the
same ordering passes exactly the same list to the stateful evaluator. The
key must distinguish siblings, even if two shapes happen to behave alike. -/
theorem orderedSiblings_unique (key : Term → String) (g : Graph) (prop child : Term)
    (disjoint : Bool) (xs : List Term)
    (inj : ∀ a b, a ∈ graphSiblings g prop child disjoint →
      b ∈ graphSiblings g prop child disjoint → key a = key b → a = b)
    (members : ∀ t, t ∈ xs ↔ t ∈ graphSiblings g prop child disjoint)
    (nd : xs.Nodup) (sorted : xs.Pairwise (fun a b => key a ≤ key b)) :
    xs = orderedSiblings key g prop child disjoint := by
  obtain ⟨unique,order,mem⟩ := orderedSiblings_exact key g prop child disjoint
  apply List.Perm.eq_of_pairwise _ sorted order
  · exact (List.perm_ext_iff_of_nodup nd unique).mpr fun t => (members t).trans (mem t).symm
  · exact fun a b ha hb ab ba =>
      inj a b ((members a).mp ha) ((mem b).mp hb) (Std.le_antisymm ab ba)

theorem qualifies_failure {α : Type} (passed : Bool) (other : List α) (test : α → Option Bool) :
    qualifies passed other test = none ↔ ∃ x ∈ other, test x = none := by
  have failed : other.mapM test = none ↔ ∃ x ∈ other, test x = none := by
    induction other with
    | nil => simp
    | cons x xs ih =>
      cases h : test x <;> cases t : xs.mapM test <;> simp [h, ← ih, t]
  rw [← failed]
  cases h : other.mapM test <;> simp [qualifies, h]

def qualified (lookup : Term → Shape) (child : Term) (disjoint : Bool)
    (allChildren : List Term) (lo : Nat) (hi : Option Nat) : Constraint := fun g x vs => do
  let other := siblings child disjoint allChildren
  let accepted ← vs.filterM fun v => do
    let passed ← lookup child g v
    qualifies passed other (fun id => lookup id g v)
  cardinality lo hi g x accepted

def conforms (g : Graph) (ts : List Target) (focus : Option Term) (test : Shape) : Option Bool := do
  let ns ← foci g ts focus
  return (← ns.mapM (test g)).all id

structure Violation where
  shape : Term
  focus : Term
  cause : Term
  path : Option Path
  value : Option Term
  message : String
  deriving DecidableEq

def failed (r : Algebra.Row) := match r.lookup "failure" with
  | some (.literal (.typed lex "http://www.w3.org/2001/XMLSchema#boolean")) =>
    lex == "true" || lex == "1"
  | _ => false

def render (base : Violation) (r : Algebra.Row) : Violation :=
  { base with
    value := r.lookup "value"
    path := match r.lookup "path" with
      | some (.resource (.iri p)) => some (.pred p)
      | _ => base.path
    message := match r.lookup "message" with
      | some (.literal (.typed lex _)) | some (.literal (.language lex ..)) => lex
      | _ => base.message }

def direct (base : Violation) (rows : Algebra.Bag) : Option (List Violation) :=
  if rows.any failed then none else some (distinct (rows.map (render base)))

inductive Answer where
  | ask (ok : Bool)
  | select (rows : Algebra.Bag)

/-- A custom validator may return ASK or SELECT, as declared.
An answer of the wrong kind or a failure row aborts validation. -/
def validator (isAsk : Bool) (answer : Answer) : Option Bool :=
  match isAsk, answer with
  | true, .ask ok => some ok
  | false, .select rows => if rows.any failed then none else some rows.isEmpty
  | _, _ => none

structure Job where
  shape : Term
  targets : List Target
  visit : Graph → Term → Option (List Violation)

structure Report where
  coverage : List (Term × List Term)
  violations : List Violation
  deriving DecidableEq

def report (g : Graph) (selected : List Job) (focus : Option Term) : Option Report := do
  let groups ← selected.mapM fun job => do
    let ns ← foci g job.targets focus
    let rows ← ns.mapM (job.visit g)
    return ((job.shape, ns), rows.flatten)
  return ⟨groups.map Prod.fst, distinct (groups.flatMap Prod.snd)⟩

theorem failure_aborts (base : Violation) (rows : Algebra.Bag) :
    direct base rows = none ↔ ∃ row ∈ rows, failed row = true := by
  simp [direct]

theorem disabled (test : Shape) (g : Graph) (x : Term) :
    active true test g x = some true := rfl

theorem focus_override (g : Graph) (ts : List Target) (x : Term) (test : Shape) :
    conforms g ts (some x) test = test g x := by
  cases h : test g x <;> simp [conforms, foci, h]

theorem cardinality_exact (g : Graph) (x : Term) (path : Path) (lo hi : Nat) :
    shape (some path) [cardinality lo (some hi)] g x = some true ↔
    lo ≤ (values g x path).length ∧ (values g x path).length ≤ hi := by
  simp [shape, cardinality]

end RDF.Validation
