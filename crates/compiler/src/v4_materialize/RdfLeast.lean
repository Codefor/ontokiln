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

/-- For a fixed ground program, seed projection preserves exactly the novel
facts when the predicate test covers every head and body. Grounding and the
Rust construction of the test are separate obligations. -/
theorem projected_novel (seed : List Quad) (program : List Clause) (keep : Quad → Bool)
    (covers : ∀ r ∈ program, ∀ f ∈ r.head :: r.body, keep f = true) (q : Quad) :
    (q ∈ evaluate (seed.filter keep) program ∧ q ∉ seed.filter keep) ↔
    (q ∈ evaluate seed program ∧ q ∉ seed) := by
  rw [(evaluate_exact (seed.filter keep) program).2, (evaluate_exact seed program).2]
  constructor
  · rintro ⟨proof, fresh⟩
    have kept : keep q = true := proof (fun f => keep f = true)
      ⟨fun _ h => (List.mem_filter.mp h).2,
       fun r hr _ => covers r hr r.head List.mem_cons_self⟩
    exact ⟨fun m h => proof m ⟨fun f hf => h.1 f (List.mem_filter.mp hf).1, h.2⟩,
      fun old => fresh (List.mem_filter.mpr ⟨old, kept⟩)⟩
  · rintro ⟨proof, fresh⟩
    refine ⟨?_, fun old => fresh (List.mem_filter.mp old).1⟩
    intro m h
    have extended : Model seed program (fun f => f ∈ seed ∨ m f) := by
      refine ⟨fun _ hf => Or.inl hf, ?_⟩
      intro r hr body
      apply Or.inr
      apply h.2 r hr
      intro f hf
      exact (body f hf).elim
        (fun old => h.1 f (List.mem_filter.mpr
          ⟨old, covers r hr f (List.mem_cons_of_mem _ hf)⟩)) id
    exact (proof _ extended).resolve_left fresh

end RDF.Rules
