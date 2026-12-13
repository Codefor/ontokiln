import crates.pack.src.v4.matching

open PackMatching

theorem omitted_index (r : Row) : ¬Pack.Valid ⟨[r],fun _ => []⟩ := by
  simp [Pack.Valid]
  exact ⟨.spo, trivial⟩
