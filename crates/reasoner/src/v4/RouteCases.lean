import crates.reasoner.src.v4.dataset_route

open DatasetRoute

theorem named_overlay : Allowed .defaultGraph false .overlay ∧
    ¬Allowed (.named true) true .overlay ∧ ¬Allowed .allNamed false .overlay ∧
    ¬Allowed (.named false) true .baseOneNamed := by simp [Allowed]
