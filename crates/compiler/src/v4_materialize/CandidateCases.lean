import crates.compiler.src.v4_materialize.CandidatesProof

open Aeneas Aeneas.Std RuleCandidates

theorem bucket_or_scan (rows : Slice Quad) (ids : Slice Usize) (empty : ids.val = []) :
    selected rows none = rows.val ∧ selected rows (some ids) = [] := by
  simp [selected, empty]
