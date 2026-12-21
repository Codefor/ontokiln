import crates.compiler.src.v4_materialize
import DecisionRust
import crates.compiler.src.v4_materialize.Profiles
import src.engine.ContractDecisions

namespace CoreV4.AP01

theorem profiles : Captured.profiles = ContractDecisions.profiles := by decide

theorem user_rules (profile : String) (count : Nat) :
    Captured.directGuard profile count = Captured.preparedGuard profile count ∧
    (Captured.preparedGuard profile count = false ↔ profile = "no-rules-v1" ∧ count ≠ 0) := by
  simp [Captured.directGuard, Captured.preparedGuard]

/-- Includes a head-only predicate, regardless of the density optimization. -/
theorem seed (used facts : List Nat) (predicate : Nat) (required : predicate ∈ used) :
    predicate ∈ Captured.seed used facts ↔ predicate ∈ facts := by
  have h : used.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem required)
  simp only [Captured.seed, h, Bool.false_eq_true, ↓reduceIte]
  split <;> simp [required]

theorem counter01 : "datalog-v1" ∈ Captured.profiles := by decide

open RDF RDF.Datalog

/-- Compare published templates with the independent RDF rules. The encoding
only renames variables, reverses two-premise conjunctions, and orders rules.
The head, constants and kind tests are never identified by a rule ID alone. -/
def signatureOf (r : Rule) :=
  let rename := fun n =>
    if r.id = "rdfs-v1:type" then
      if n = "y" then "a" else if n = "z" then "b" else n
    else if r.id = "rdfs-v1:subclass-transitive" || r.id = "rdfs-v1:subproperty-transitive" then
      if n = "x" then "a" else if n = "y" then "b" else if n = "z" then "c" else n
    else if n = "z" then "c" else n
  let cell : Cell → String
    | .var n => "?" ++ rename n
    | .fixed (some (.resource (.iri p))) => "<" ++ p ++ ">"
    | _ => "invalid"
  let row := fun a : Atom => if a.graph = .fixed none then [cell a.s, cell a.p, cell a.o] else []
  let swap := ["rdfs-v1:property","rdfs-v1:domain","rdfs-v1:range"].contains r.id
  (r.id, row r.head, ((if swap then r.body.reverse else r.body).map row),
    r.filters.map fun (v,k) =>
      (match k with | .iri => "isIRI" | .resource => "isResource" | .literal => "isLiteral",
       "?" ++ rename v))

def tagged {α : Type} (item : String × α) := ("rdfs-v1:" ++ item.1, item.2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem templates :
    Captured.schema.map tagged =
      ([1,0,5,4,2,3] : List Nat).filterMap (fun i => (Profiles.schema[i]?).map signatureOf) ∧
    Captured.inverse.map tagged = Profiles.inverses.map signatureOf := by
  constructor <;> rfl

theorem extensions (p : String) : Captured.extended p = true ↔
    p = "rdfs-property-chain-v1" := by simp [Captured.extended]

theorem list_edges (n : Nat) : Captured.oneEdge n = true ↔ n = 1 := by
  simp [Captured.oneEdge]
  omega

theorem step (blank fresh rev : Bool) (n : Nat) :
    (Captured.cursor blank fresh n = true ↔ blank ∧ fresh ∧ n < 16) ∧
    Captured.endpoints n rev = (if rev then (n+1,n) else (n,n+1)) := by
  simp [Captured.cursor, Captured.endpoints, and_assoc]

/-- At each RDF cons cell the first/rest edge lookup is functional or
rejected. A second visit to a cursor can never lead to nil. -/
def walk (n : Nat) (seen : List Nat) : List Nat → Bool
  | [] => decide (n ≠ 0)
  | x::xs => Captured.cursor true (decide (x ∉ seen)) n && walk (n+1) (x::seen) xs

theorem list_guard (xs seen : List Nat) (n : Nat) (bound : n ≤ 16) :
    walk n seen xs = true ↔ xs.Nodup ∧ (∀ x ∈ xs, x ∉ seen) ∧
      0 < n + xs.length ∧ n + xs.length ≤ 16 := by
  induction xs generalizing n seen with
  | nil => simp [walk]; omega
  | cons x xs ih =>
    rw [walk, Bool.and_eq_true]
    by_cases ok : n < 16
    · rw [ih (x::seen) (n+1) ok]
      simp [Captured.cursor, ok]
      grind
    · simp [Captured.cursor, ok]
      omega

def indexSeed (ps : List (Option Nat)) (facts : List Nat) :=
  if none ∈ ps then facts else Captured.seed (ps.filterMap id) facts

theorem variable_and_fixed (ps : List (Option Nat)) (facts : List Nat) (p : Nat)
    (needed : none ∈ ps ∨ some p ∈ ps) :
    p ∈ indexSeed ps facts ↔ p ∈ facts := by
  unfold indexSeed
  split
  · rfl
  · apply seed
    exact List.mem_filterMap.mpr ⟨some p, by grind, rfl⟩

theorem no_invalid_head {α : Type} (status : Nat) (explicit derived : List α) :
    (Captured.emitBuild status explicit derived = none ↔ status ≠ 0) ∧
    (∀ xs, Captured.emitBuild status explicit derived = some xs ↔
      status = 0 ∧ xs = explicit ++ derived) := by
  by_cases h : status = 0 <;> simp [Captured.emitBuild,h,eq_comm]

theorem counter01list : Captured.oneEdge 1 = true := by decide

theorem list_spec (values : Nat) :
    Captured.oneEdge values = ContractDecisions.oneListEdge values := by
  apply Bool.eq_iff_iff.mpr
  simp [list_edges, ContractDecisions.oneListEdge]

/-- Only novel inferences are appended. Filtering out asserted heads
preserves the least closure even if an assertion is independently derivable. -/
theorem published {α : Type} [DecidableEq α] (rs : List (Materialization.Rule α))
    (seed facts : List α) (complete : Materialization.LeastClosure rs seed facts) :
    let novel := facts.filter fun x => decide (x ∉ seed)
    ∃ rows, Captured.emitBuild 0 seed novel = some rows ∧
      Materialization.LeastClosure rs seed rows ∧ ∀ x ∈ novel, x ∉ seed := by
  intro novel
  have eq (x : α) : x ∈ seed ++ novel ↔ x ∈ facts := by
    have h : x ∈ seed → x ∈ facts := fun hx => complete.1 hx
    simp [novel]
    grind
  refine ⟨seed ++ novel, rfl, ⟨fun x hx => (eq x).mpr (complete.1 hx), ?_, ?_⟩, ?_⟩
  · intro r hr ready
    exact (eq _).mpr (complete.2.1 r hr fun x hx => (eq _).mp (ready x hx))
  · intro p closed contains x hx
    exact complete.2.2 p closed contains x ((eq x).mp hx)
  · intro x hx
    exact of_decide_eq_true (List.mem_filter.mp hx).2

end CoreV4.AP01
