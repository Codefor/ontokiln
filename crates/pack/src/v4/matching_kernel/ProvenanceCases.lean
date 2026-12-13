import crates.pack.src.v4.matching_kernel.ProvenanceProof

open Aeneas Aeneas.Std PackProvenance

-- A one-element interval containing the first out-of-range ID is invalid.
theorem document_limit (ids : Slice U32) (docs : Nat) (bad : document ids 0 = docs) :
    ¬Entries ids 0 1 docs 0 := by
  intro ok
  have bound := (ok 0 (by decide) (by decide)).1
  omega
