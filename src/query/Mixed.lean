import src.query.ConstructScope

/-! Parsed request assets. SELECT s/p/o is an engine convention: every
solution must be a triple. CONSTRUCT uses RDF template semantics: skip just
the invalid statements. Only CONSTRUCT allocates a blank-node scope. -/
namespace RDF.Mixed
open Algebra Derived Fresh

inductive Stage where
  | build (plan : Plan)
  | project (patterns : List Pattern) (initial : Bag) (columns : List String) (unique : Bool)

def reader : Stage → Plan
  | .build q => q
  | .project ps xs cols u => ⟨"", [], ps, xs, cols, u⟩

def plans : List Stage → List Plan
  | [] => []
  | .build q :: rest => q :: plans rest
  | .project .. :: rest => plans rest

def emit : Stage → Bag → Option (List Triple)
  | .build q, xs => some (construct q.scope q.templates xs)
  | .project _ _ cols _, xs => fromSelect cols xs

def canonical (q : Stage) (d : Data) := solutions (reader q) d
def reference (q : Stage) : Asset := fun d => emit q (canonical q d)

/-- Projection consumes no scope. Its input constants and bindings must
nevertheless be independent of all scopes reserved by the request. -/
def Safe (base : Data) (prior : List Triple) (qs : List Stage) :=
  Scoped base prior (plans qs) ∧
  ∀ s ∈ (plans qs).map Plan.scope, ∀ q ∈ qs, CleanPlan s (reader q)

def run (base : Data) (choose : Stage → Data → Bag) :
    List Triple → List Stage → Option (List Triple)
  | prior, [] => some prior
  | prior, q :: qs => do
    let rows ← emit q (choose q (overlay base prior))
    run base choose (prior ++ rows) qs

end RDF.Mixed
