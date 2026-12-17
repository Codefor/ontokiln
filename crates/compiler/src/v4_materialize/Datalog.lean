import crates.compiler.src.v4_materialize.RdfRules

/-! Positive, range-restricted Datalog over parsed RDF. A substitution is
a function on names, including the physical default graph as a possible
graph binding. No dependency on Rust slots, joins or scheduling. -/
namespace RDF.Datalog
open Rules

abbrev Value := Option Term
abbrev Env := String → Value

inductive Cell where
  | fixed (v : Value)
  | var (name : String)
  deriving DecidableEq

structure Atom where
  graph : Cell
  s : Cell
  p : Cell
  o : Cell
  deriving DecidableEq

inductive Kind where
  | iri | resource | literal
  deriving DecidableEq

structure Rule where
  id : String
  head : Atom
  body : List Atom
  filters : List (String × Kind) := []

def cells (a : Atom) := [a.graph, a.s, a.p, a.o]

def names (a : Atom) := (cells a).filterMap fun
  | .var n => some n
  | _ => none

def vars (r : Rule) := distinct (r.body.flatMap names)

def holds (k : Kind) (v : Value) : Bool :=
  match k, v with
  | .iri, some (.resource (.iri _)) | .resource, some (.resource _)
  | .literal, some (.literal _) => true
  | _, _ => false

private def legal (k : Value → Bool) : Cell → Bool
  | .fixed v => k v
  | .var n => !n.isEmpty && n.toList.all (fun c => c.isAlphanum || c == '_')

def validAtom (a : Atom) : Bool :=
  legal (fun g => g.isNone || holds .resource g) a.graph &&
  legal (holds .resource) a.s && legal (holds .iri) a.p && legal Option.isSome a.o

def validRule (r : Rule) : Bool :=
  !r.id.isEmpty && !r.body.isEmpty && r.body.length ≤ 16 &&
  (r.head :: r.body).all validAtom && (names r.head).all (vars r).contains &&
  r.filters.all (fun (n, _) => (vars r).contains n)

def valid (rs : List Rule) : Bool :=
  rs.all validRule && decide (rs.map Rule.id).Nodup

def read (σ : Env) : Cell → Value
  | .fixed v => v
  | .var n => σ n

def subst (σ : Env) (a : Atom) : Option Quad := do
  check ⟨read σ a.graph, ← read σ a.s, ← read σ a.p, ← read σ a.o⟩

/-- Invalid head kinds are errors only when the complete body holds.
An impossible body or a false guard supplies no instance. -/
structure Instance where
  body : List Quad
  conclusion : Option Quad
  deriving DecidableEq

def instantiate (r : Rule) (σ : Env) : Option Instance := do
  guard (r.filters.all fun (n, k) => holds k (σ n))
  return ⟨← r.body.mapM (subst σ), subst σ r.head⟩

def domain (seed : List Quad) (rs : List Rule) : List Value :=
  distinct <| none :: (seed.flatMap fun q =>
    let a := flatten q
    [a.graph, some a.subject, some a.predicate, some a.object]) ++
    (rs.flatMap fun r => (r.head :: r.body).flatMap cells).filterMap fun
      | .fixed v => some v
      | .var _ => none

/-- Total assignments on the variables of one rule. Outside its scope a
name has no binding. Repeated occurrences necessarily agree. -/
def Assignment (d : List Value) (ns : List String) (σ : Env) : Prop :=
  (∀ x ∈ ns, σ x ∈ d) ∧ (∀ x, x ∉ ns → σ x = none)

def assignments (d : List Value) : List String → List Env
  | [] => [fun _ => none]
  | n :: ns => d.flatMap fun v =>
    (assignments d ns).map fun σ x => if x = n then v else σ x

def instances (d : List Value) (rs : List Rule) :=
  rs.flatMap fun r => (assignments d (vars r)).filterMap (instantiate r)

def clauses (xs : List Instance) : List Clause :=
  xs.filterMap fun i => i.conclusion.map (fun q => ⟨i.body, q⟩)

def violation (xs : List Instance) (facts : List Quad) : Bool :=
  xs.any (fun i => i.conclusion.isNone && i.body.all facts.contains)

def build (seed : List Quad) (rs : List Rule) : Option (List Quad) :=
  let xs := instances (domain seed rs) rs
  let facts := evaluate seed (clauses xs)
  if valid rs && !violation xs facts then some facts else none

/-- A semantic model is closed under every satisfying substitution.
Errors are checked separately on the least such relation. -/
def Satisfies (seed : List Quad) (rs : List Rule) (m : Relation) : Prop :=
  (∀ q ∈ seed, m q) ∧
  ∀ r ∈ rs, ∀ σ, Assignment (domain seed rs) (vars r) σ →
    ∀ b q, instantiate r σ = some ⟨b, some q⟩ → (∀ f ∈ b, m f) → m q

def consequence (seed : List Quad) (rs : List Rule) (q : Quad) : Prop :=
  ∀ m, Satisfies seed rs m → m q

def BadHead (seed : List Quad) (rs : List Rule) : Prop :=
  ∃ r ∈ rs, ∃ σ, Assignment (domain seed rs) (vars r) σ ∧
    ∃ b, instantiate r σ = some ⟨b, none⟩ ∧ ∀ f ∈ b, consequence seed rs f

theorem assignments_exact (d : List Value) (ns : List String) (σ : Env) :
    σ ∈ assignments d ns ↔ Assignment d ns σ := by
  induction ns generalizing σ with
  | nil =>
    simp [assignments, Assignment, funext_iff]
  | cons n ns ih =>
    simp only [assignments, List.mem_flatMap, List.mem_map, ih]
    constructor
    · rintro ⟨v, hv, ρ, ⟨inside, outside⟩, rfl⟩
      constructor
      · intro x hx
        dsimp only
        split
        · exact hv
        · exact inside x ((List.mem_cons.mp hx).resolve_left (by assumption))
      · intro x hx
        simp only [List.mem_cons, not_or] at hx
        exact (ite_eq_right hx.1).trans (outside x hx.2)
    · rintro ⟨inside, outside⟩
      let ρ := fun x => if x ∈ ns then σ x else none
      refine ⟨σ n, inside _ List.mem_cons_self, ρ, ⟨?_, ?_⟩, ?_⟩
      · intro x h
        simpa [ρ, h] using inside x (List.mem_cons_of_mem _ h)
      · intro x h
        simp [ρ, h]
      · funext x
        by_cases h : x = n
        · simp [h]
        · by_cases hx : x ∈ ns
          · simp [ρ, h, hx]
          · simp [ρ, h, hx, outside x (by simp [h, hx])]

theorem instances_exact (d : List Value) (rs : List Rule) (i : Instance) :
    i ∈ instances d rs ↔ ∃ r ∈ rs, ∃ σ, Assignment d (vars r) σ ∧ instantiate r σ = some i := by
  simp [instances, List.mem_flatMap, List.mem_filterMap, assignments_exact]

private theorem clause_exact (xs : List Instance) (c : Clause) :
    c ∈ clauses xs ↔ (⟨c.body, some c.head⟩ : Instance) ∈ xs := by
  rw [clauses, List.mem_filterMap]
  constructor
  · rintro ⟨⟨b, _ | q⟩, h, eq⟩ <;> simp at eq
    subst c
    exact h
  · exact fun h => ⟨_, h, rfl⟩

theorem models_exact (seed : List Quad) (rs : List Rule) (m : Relation) :
    Model seed (clauses (instances (domain seed rs) rs)) m ↔ Satisfies seed rs m := by
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · intro h r hr σ hσ b q hi
    exact h ⟨b, q⟩ ((clause_exact _ _).mpr ((instances_exact _ _ _).mpr ⟨r, hr, σ, hσ, hi⟩))
  · intro h c hc
    obtain ⟨r, hr, σ, hσ, hi⟩ := (instances_exact _ _ _).mp ((clause_exact _ _).mp hc)
    exact h r hr σ hσ c.body c.head hi

theorem closure_exact (seed : List Quad) (rs : List Rule) (q : Quad) :
    q ∈ evaluate seed (clauses (instances (domain seed rs) rs)) ↔ consequence seed rs q := by
  rw [(evaluate_exact _ _).2]
  simp only [entails, consequence, models_exact]

private theorem errors_exact (seed : List Quad) (rs : List Rule) :
    let xs := instances (domain seed rs) rs
    violation xs (evaluate seed (clauses xs)) = true ↔ BadHead seed rs := by
  simp only [violation, List.any_eq_true, Bool.and_eq_true, Option.isNone_iff_eq_none,
    List.all_eq_true, List.contains_iff_mem, closure_exact, instances_exact]
  constructor
  · rintro ⟨⟨b, h⟩, ⟨r, hr, σ, hσ, hi⟩, eq, hb⟩
    change h = none at eq
    exact ⟨r, hr, σ, hσ, b, eq ▸ hi, hb⟩
  · rintro ⟨r, hr, σ, hσ, b, hi, hb⟩
    exact ⟨⟨b, none⟩, ⟨r, hr, σ, hσ, hi⟩, rfl, hb⟩

theorem rejection_exact (seed : List Quad) (rs : List Rule) :
    build seed rs = none ↔ valid rs = false ∨ BadHead seed rs := by
  have h := errors_exact seed rs
  dsimp only at h
  rw [← h]
  simp [build]
  grind

theorem build_exact (seed : List Quad) (rs : List Rule) (facts : List Quad)
    (ok : build seed rs = some facts) :
    facts.Nodup ∧ ∀ q, q ∈ facts ↔ consequence seed rs q := by
  unfold build at ok
  dsimp only at ok
  split at ok <;> simp at ok
  subst facts
  exact ⟨(evaluate_exact _ _).1, closure_exact seed rs⟩

end RDF.Datalog
