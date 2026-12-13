import crates.reasoner.src.v4.dataset_route

open DatasetRoute

theorem visible_names : Listed [(3,false)] 0 3 (some false) ∧
    ¬Listed [(3,false)] 0 3 (some true) ∧ ¬Listed [(0,true)] 0 0 none := by
  simp [Listed]
