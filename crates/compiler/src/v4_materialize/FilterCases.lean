import crates.compiler.src.v4_materialize.filters

open MaterializationFilters

theorem resource_tags : Holds .resource 66 ∧ Holds .resource 73 ∧ ¬Holds .resource 76 ∧
    ¬Holds .iri 66 ∧ Holds .literal 76 := by simp [Holds]
