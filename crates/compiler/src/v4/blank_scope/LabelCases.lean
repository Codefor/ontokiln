import crates.compiler.src.v4.blank_scope.Spec

open BlankScope

-- Document 12, blank 3 is f12n3, not f3n12.
theorem document_order : Label 12 3 [102,49,50,110,51] := by
  exact ⟨[49,50], [51], ⟨by decide, by simp [digit], rfl⟩,
    ⟨by decide, by simp [digit], rfl⟩, rfl⟩
