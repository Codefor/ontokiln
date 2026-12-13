import crates.pack.src.v4.dictionary.Spec

open PackDictionary

theorem exact_spelling : Canonical [65,66] [65,66] ∧ ¬Canonical [65,66] [65,98] := by
  simp [Canonical]
