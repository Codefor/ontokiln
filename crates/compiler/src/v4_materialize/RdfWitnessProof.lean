import crates.compiler.src.v4_materialize.RdfSaturationProof

/-! All premises together, with one real derivation. The list-backed
collection witnesses are instantiations of the interface contracts. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RuleBinding.Source (Slots envOf coordinates valueOf)
open RDF.Datalog
namespace RdfRefinement

namespace Example
def a (iri : String) : Atom :=
  ⟨.fixed none, .var "x", .fixed (some (.resource (.iri iri))), .var "x"⟩

def rule : Rule := ⟨"copy", a "urn:q", [a "urn:p"], [("x", .iri)]⟩
def quad (iri : String) : RDF.Quad :=
  ⟨none, ⟨.iri "urn:p", iri, .resource (.iri "urn:p")⟩⟩
def seed := [quad "urn:p"]
def code : Code
  | none => RuleHead.defaultGraph
  | some (.resource (.iri "urn:p")) => 0#u32
  | _ => 1#u32

def tags : Slice U8 := Slice.from [73#u8, 73#u8] (by scalar_tac)
def slot : Index := fun _ => 0#usize
def p : Program := ⟨patternOf code slot rule.head,
  ⟨Slice.from [patternOf code slot (a "urn:p")] (by scalar_tac)⟩,
  ⟨Slice.from [(.Iri, 0#usize)] (by scalar_tac)⟩, 1#usize⟩
def program := Slice.from [p] (by scalar_tac)
def rows := Slice.from (seed.map (encode code)) (by simp [seed]; scalar_tac)

private theorem law : Codec (domain seed [rule]) tags code := by
  have active : ∀ v ∈ domain seed [rule], v = none ∨
      v = some (.resource (.iri "urn:p")) ∨ v = some (.resource (.iri "urn:q")) := by
    simp [domain, seed, rule, cells, a, quad, RDF.flatten]
  refine ⟨rfl, ?_, ?_⟩
  · intro x hx y hy
    rcases active x hx with rfl | rfl | rfl <;>
      rcases active y hy with rfl | rfl | rfl <;> decide +kernel
  · intro v hv k
    rcases active v hv with rfl | rfl | rfl <;> cases k <;>
      simp [MaterializationFilters.Holds, MaterializationFilters.decode, kind, holds] <;>
      decide +kernel

private theorem compiled : Compiled code [rule] program.val := by
  have l : Layout code slot rule p := by
    refine ⟨?_, ?_, rfl, rfl, rfl⟩
    · simp [vars, rule, names, a, cells]
    · intro x _
      exact (by decide : (0#usize).val < (1#usize).val)
  simp [Compiled, program]
  exact ⟨slot, l⟩

/-- Each implementation of the stores must produce just the q fact.
The concrete store witnesses below also discharge those premises. -/
theorem nonempty_run :
    ∃ (api : frontier.FactSet (List Row) (List Row))
      (m : relation.BucketStore (U32 → Slice Usize) U32)
      (n : relation.BucketStore (RuleRelation.Pair → Slice Usize) RuleRelation.Pair),
      RuleFrontier.FactsContract api (fun xs q => q ∈ xs) id ∧
      RuleRelation.StoreContract m (fun buckets k => (buckets k).val.map UScalar.val) ∧
      RuleRelation.StoreContract n (fun buckets k => (buckets k).val.map UScalar.val) ∧
      saturation.checked api m n program tags rows ⦃ r => ∃ result, r = some result ∧
        result.1.status = .Done ∧ result.1.inferred.val = [encode code (quad "urn:q")] ⦄ := by
  obtain ⟨api, facts⟩ := RuleSaturation.facts_witness
  obtain ⟨m, single⟩ := RuleSaturation.store_witness U32
  obtain ⟨n, pair⟩ := RuleSaturation.store_witness RuleRelation.Pair
  refine ⟨api, m, n, facts, single, pair, ?_⟩
  have cap : (closure seed [rule]).length ≤ Usize.max := by
    have len : (closure seed [rule]).length = 2 := by decide +kernel
    rw [len]
    scalar_tac
  apply Aeneas.Std.WP.spec_mono
    (checked_exact facts single pair program tags rows seed [rule] code
      (by decide +kernel) law compiled (fun _ => Iff.rfl) cap)
  intro r post
  cases r with
  | none => contradiction
  | some result =>
    change Exact seed [rule] code rows.val result.1.status result.1.inferred.val at post
    have out : build seed [rule] = some [quad "urn:p", quad "urn:q"] := by decide +kernel
    rw [Exact, out] at post
    obtain ⟨ok, nd, mem, _⟩ := post
    refine ⟨result, rfl, ok, ?_⟩
    have neq : encode code (quad "urn:q") ≠ encode code (quad "urn:p") := by decide +kernel
    have sole (row : Row) : row ∈ result.1.inferred.val ↔ row = encode code (quad "urn:q") := by
      simp [mem, rows, seed]
      grind
    exact List.perm_singleton.mp ((List.perm_ext_iff_of_nodup nd (by simp)).mpr (by simp [sole]))

end Example
end RdfRefinement
