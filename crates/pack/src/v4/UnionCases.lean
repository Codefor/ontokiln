import crates.pack.src.v4.dataset_union

open DatasetUnion

theorem collapse_graphs :
    adjacent none [spo ⟨0,⟨4,1,2,3⟩,true⟩,spo ⟨1,⟨7,1,2,3⟩,false⟩,⟨1,2,9⟩] =
      [⟨1,2,3⟩,⟨1,2,9⟩] := by decide
