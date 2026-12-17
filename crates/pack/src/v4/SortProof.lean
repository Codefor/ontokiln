import crates.pack.src.v4.CompileRowsProof
import crates.pack.src.v4.transfer

/-! Model the external unstable sort as movement of input positions.
No stability or deterministic ordering within a tie is required. The
index list is a proof witness, never allocated by the Rust adapter. -/
open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas
namespace RowTransfer.Source
open CompileRows.Source

def Moves {A : Type} (key : A → List Nat) (xs ys : List A) : Prop :=
  ∃ order : List (Fin xs.length),
    ordered (fun i => key xs[i.val]) (List.finRange xs.length) order ∧
    ys = order.map (fun i => xs[i.val])

theorem possible {A : Type} (key : A → List Nat) (xs : List A) :
    ∃ ys, Moves key xs ys := by
  let cmp := fun i j : Fin xs.length => decide (key xs[i.val] ≤ key xs[j.val])
  let is := List.finRange xs.length
  let js := is.mergeSort cmp
  refine ⟨_, js, ⟨List.mergeSort_perm _ _, ?_⟩, rfl⟩
  rw [List.pairwise_map]
  have sorted : js.Pairwise (fun i j => cmp i j = true) :=
    List.pairwise_mergeSort
      (by intro a b c; simp only [cmp, decide_eq_true_iff]; exact le_trans)
      (by intro a b; simp only [cmp, Bool.or_eq_true, decide_eq_true_iff]; exact le_total _ _) is
  exact sorted.imp (fun h => of_decide_eq_true h)

def ByKey (key : Statement → Result (Aeneas.Std.Array U32 4#usize))
    (xs ys : List Statement) : Prop :=
  ∃ f, (∀ s, key s ⦃ q => q.val.map UScalar.val = f s ⦄) ∧ Moves f xs ys

theorem key_exact (s : Statement) :
    compile_rows.statement_key s ⦃ q => q.val = (row s).quad ⦄ := by
  simp [compile_rows.statement_key, row]

theorem whole_records {xs ys : List Statement} (moved : ByKey compile_rows.statement_key xs ys) :
    ordered (fun r => r.quad.map UScalar.val) (xs.map row) (ys.map row) := by
  obtain ⟨f, key, is, ⟨perm, order⟩, rfl⟩ := moved
  have correct : f = fun s => (row s).quad.map UScalar.val := by
    funext s
    symm
    simpa [compile_rows.statement_key, row] using key s
  subst f
  have recover : (List.finRange xs.length).map (fun i => xs[i.val]) = xs := by
    simp only [List.finRange, List.map_ofFn, Function.comp_def, List.ofFn_getElem]
  constructor
  · exact ((perm.map (fun i => xs[i.val])).trans (List.Perm.of_eq recover)).map row
  · simp only [List.map_map, Function.comp_def]
    exact order

end RowTransfer.Source
