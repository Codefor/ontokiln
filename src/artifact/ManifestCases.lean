import src.artifact.binding

open ManifestBinding

theorem same_size_wrong_digest :
    let decode := fun _ : List Nat => some (3,4)
    Binds id decode [8,9] ⟨2,[8,9],4⟩ 3 ∧ ¬Binds id decode [9,8] ⟨2,[8,9],4⟩ 3 := by
  simp [Binds]
