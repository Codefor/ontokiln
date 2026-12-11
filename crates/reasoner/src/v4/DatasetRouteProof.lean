import DatasetRust
import crates.reasoner.src.v4.dataset_route

open Aeneas Aeneas.Std ontokiln_reasoner.v4

namespace DatasetRoute

def decodeScope : dataset_route.Scope → Scope
  | .DefaultGraph => .defaultGraph
  | .AllNamed => .allNamed
  | .Named _ listed => .named listed
  | .AbsentNamed => .absentNamed

def sources : dataset_route.Route → List Source
  | .DefaultUnion => [.baseDefault, .overlay]
  | .OverlayOnly => [.overlay]
  | .AllNamed => [.baseAllNamed]
  | .OneNamed _ => [.baseOneNamed]
  | .Empty => []

theorem routing_exact (scope : dataset_route.Scope) (packTerms : Bool) :
    dataset_route.route scope packTerms ⦃ chosen =>
      ∀ src, src ∈ sources chosen ↔ Allowed (decodeScope scope) packTerms src ⦄ := by
  cases scope <;> cases packTerms
  all_goals
    try (rename_i listed; cases listed)
  all_goals
    simp only [dataset_route.route, decodeScope, Bool.false_eq_true, ↓reduceIte,
      Aeneas.Std.WP.spec_ok]
    intro src
    cases src <;> simp [sources, Allowed]

/-- A named scan cannot query a different stored graph from the request. -/
theorem forwards_graph (scope : dataset_route.Scope) (packTerms : Bool) :
    dataset_route.route scope packTerms ⦃ chosen =>
      ∀ id, chosen = .OneNamed id ↔ scope = .Named id true ∧ packTerms = true ⦄ := by
  cases scope <;> cases packTerms
  all_goals
    try (rename_i listed; cases listed)
  all_goals
    simp [dataset_route.route]

/-- info: 'DatasetRoute.forwards_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forwards_graph

/-- info: 'DatasetRoute.routing_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms routing_exact

end DatasetRoute
