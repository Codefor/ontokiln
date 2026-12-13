import crates.pack.src.v4.Rdf

/-! SPARQL 1.1 §§15, 18 over parsed operations. Rows have unique variable
names. Absence is UNDEF. A bag is a list up to permutation until ordered.
Scalar evaluation is a parameter, with none for expression errors. -/
namespace RDF.Algebra

abbrev Row := List (String × Term)
abbrev Bag := List Row
abbrev Expr (α : Type) := Row → Option α

def compatible (l r : Row) : Bool :=
  l.all fun (x, t) => r.all fun (y, u) => x != y || t == u

def shared (l r : Row) : Bool := l.any fun (x, _) => (r.lookup x).isSome

def merge (l r : Row) : Row :=
  l ++ r.filter fun (k, _) => (l.lookup k).isNone

def pairs (l : Row) (ys : Bag) :=
  (ys.filter (compatible l)).map (merge l)

def join (xs ys : Bag) : Bag := xs.flatMap (fun l => pairs l ys)
def union (xs ys : Bag) : Bag := xs ++ ys

def restrict (xs : Bag) (test : Expr Bool) :=
  xs.filter fun row => test row == some true

def optional (xs ys : Bag) (test : Expr Bool := fun _ => some true) : Bag :=
  xs.flatMap fun l =>
    let matches' := restrict (pairs l ys) test
    if matches'.isEmpty then [l] else matches'

def minus (xs ys : Bag) : Bag :=
  xs.filter fun l => !(ys.any fun r => shared l r && compatible l r)

def lateral (xs : Bag) (right : Row → Bag) : Bag :=
  xs.flatMap fun l => pairs l (right l)

def existsFilter (xs : Bag) (right : Row → Bag) (negated := false) :=
  xs.filter fun l => (right l).isEmpty == negated

def extend (xs : Bag) (name : String) (expr : Expr Term) : Bag :=
  xs.map fun l => match expr l with
    | none => l
    | some t => (name, t) :: l

def project (xs : Bag) (cols : List String) : Bag :=
  xs.map fun row => cols.filterMap fun x => (row.lookup x).map (x, ·)

def select (xs : Bag) (cols : List String) (unique := false) : Bag :=
  if unique then distinct (project xs cols) else project xs cols

def ask (xs : Bag) := !xs.isEmpty

def values (cols : List String) (rows : List (List (Option Term))) : Option Bag := do
  guard (decide cols.Nodup && rows.all fun row => row.length == cols.length)
  return rows.map fun row => (cols.zip row).filterMap fun (x, v) => v.map (x, ·)

def group (xs : Bag) (keys : List String) : List (Row × Bag) :=
  let groups := if keys.isEmpty then [[]] else select xs keys true
  groups.map fun k => (k, xs.filter fun r => project [r] keys == [k])

def count (xs : Bag) (expr : Expr Term) (unique := false) :=
  let terms := xs.filterMap expr
  if unique then (distinct terms).length else terms.length

def slice (xs : Bag) (offset : Nat) (limit : Option Nat) :=
  let rest := xs.drop offset
  match limit with
  | some n => rest.take n
  | none => rest

def order (xs : Bag) (le : Row → Row → Bool) := xs.mergeSort le

inductive Slot where
  | fixed (t : Term)
  | var (n : String)

structure Pattern where
  graph : Option Slot
  s : Slot
  p : Slot
  o : Slot

structure Data where
  graph : List Triple
  named : List (Resource × Triple)

def data (seed closed : List Quad) (v : View) (overlay : List Triple := []) : Data :=
  ⟨distinct (unionGraph seed closed v ++ overlay),
    (quads seed closed v).filterMap fun q => q.graph.map (·, q.triple)⟩

def unify (row : Row) (slot : Slot) (t : Term) : Option Row :=
  match slot with
  | .fixed u => if u = t then some row else none
  | .var x => match row.lookup x with
    | none => some ((x, t) :: row)
    | some u => if u = t then some row else none

def matchTriple (pat : Pattern) (row : Row) (t : Triple) : Option Row := do
  let r ← unify row pat.s (.resource t.subject)
  let r ← unify r pat.p (.resource (.iri t.predicate))
  unify r pat.o t.object

def scan (d : Data) (pat : Pattern) : Bag :=
  match pat.graph with
  | none => d.graph.filterMap (matchTriple pat [])
  | some g => d.named.filterMap fun (n, t) => do
    matchTriple pat (← unify [] g (.resource n)) t

def bgp (d : Data) (ps : List Pattern) (initial : Bag := [[]]) : Bag :=
  ps.foldl (fun acc p => join acc (scan d p)) initial

theorem compatible_iff (l r : Row) :
    compatible l r ↔ ∀ a ∈ l, ∀ b ∈ r, a.1 = b.1 → a.2 = b.2 := by
  simp [compatible, List.all_eq_true]
  grind

theorem join_exact (xs ys : Bag) (row : Row) :
    row ∈ join xs ys ↔ ∃ l ∈ xs, ∃ r ∈ ys, compatible l r ∧ merge l r = row := by
  simp [join, pairs, List.mem_flatMap, List.mem_map, List.mem_filter, and_assoc]

theorem multiplicity (xs ys : Bag) (row : Row) :
    (join xs ys).count row =
      (xs.map fun l => (ys.filter fun r => compatible l r && merge l r == row).length).sum := by
  rw [join, List.count_flatMap]
  simp [Function.comp_def, pairs, List.count_eq_length_filter, List.filter_map, List.filter_filter, Bool.and_comm]

theorem minus_exact (xs ys : Bag) (row : Row) :
    row ∈ minus xs ys ↔ row ∈ xs ∧ ∀ r ∈ ys, shared row r → ¬compatible row r := by
  simp [minus]

theorem optional_unmatched (l : Row) (ys : Bag) (test : Expr Bool)
    (miss : ∀ r ∈ ys, compatible l r → test (merge l r) ≠ some true) :
    optional [l] ys test = [l] := by
  have h : restrict (pairs l ys) test = [] := by
    simp [restrict, pairs, List.filter_eq_nil_iff]
    rintro _ x hx hc rfl
    exact miss x hx hc
  simp [optional, h]

theorem projection_size (xs : Bag) (columns : List String) :
    (select xs columns false).length = xs.length := by simp [select, project]

theorem distinct_exact (xs : Bag) (columns : List String) (r : Row) :
    (select xs columns true).count r = if r ∈ project xs columns then 1 else 0 := by
  simp [select, (distinct_nodup _).count]

theorem named_isolation (xs ys : List Quad) (v : View) (overlay : List Triple) :
    (data xs ys v overlay).named = (data xs ys v []).named := rfl

end RDF.Algebra
