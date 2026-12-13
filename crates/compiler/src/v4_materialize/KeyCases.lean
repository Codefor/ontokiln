import crates.compiler.src.v4_materialize.bucket_key

open MaterializationBucket

theorem bound_key : Allows none 3 ∧ Allows (some 3) 3 ∧ ¬Allows (some 4) 3 := by
  simp [Allows]
