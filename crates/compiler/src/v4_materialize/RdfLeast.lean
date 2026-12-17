import crates.compiler.src.v4_materialize.RdfRules
import crates.compiler.src.v4_materialize

/-! Relate the earlier semi-naive *model* to RDF. No Rust program or
variable-instantiation algorithm is imported by the reference evaluator. -/
namespace RDF.Rules
open Materialization

def translate (r : Clause) : Rule Quad := ⟨r.body, r.head⟩

theorem ground_refinement (seed : List Quad) (program : List Clause)
    (nonempty : ∀ r ∈ program, r.body ≠ []) :
    ∃ result, materialize (seed ++ program.map Clause.head) (program.map translate) seed =
      some result ∧ ∀ q, q ∈ result ↔ q ∈ evaluate seed program := by
  have covers : ∀ r ∈ program.map translate, r.head ∈ seed ++ program.map Clause.head := by
    intro r h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨c, hc, rfl⟩)
  have positive : ∀ r ∈ program.map translate, r.body ≠ [] := by
    intro r h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact nonempty c hc
  obtain ⟨result, ok, incl, closed, least⟩ := materialize_returns_least_closure
    _ _ seed (fun {_} h => List.mem_append_left _ h) covers positive
  refine ⟨result, ok, fun q => ?_⟩
  rw [(evaluate_exact seed program).2]
  constructor
  · intro member m model
    apply least m _ model.1 _ member
    intro r h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact model.2 c hc
  · intro h
    exact h (· ∈ result) ⟨fun _ hs => incl hs,
      fun r hr => closed (translate r) (List.mem_map.mpr ⟨r, hr, rfl⟩)⟩

end RDF.Rules
