import crates.reasoner.src.v4.dataset_route

open DatasetRoute

theorem overlap : Merged [1] [1,2] (fun _ => True) [1,2] ∧
    ¬Merged [1] [1,2] (fun _ => True) [1,1,2] := by
  simp [Merged]
