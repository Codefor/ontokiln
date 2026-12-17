import crates.compiler.src.v4.source_ids

open SourceIds

theorem shared_slot :
    let ix := [Word.mk 10 1 9, Word.mk 10 1 4, Word.mk 20 1 7].foldl SourceIds.insert ⟨[],fun _ => 99⟩
    ix.entries = [(10,1),(20,1)] ∧ [ix.lookup 9,ix.lookup 4,ix.lookup 7] = [0,0,1] := by
  decide

theorem later_shared_spelling :
    let ix := [Word.mk 10 1 9, Word.mk 20 2 4, Word.mk 20 2 7].foldl SourceIds.insert ⟨[],fun _ => 99⟩
    ix.entries = [(10,1),(20,2)] ∧ [ix.lookup 9,ix.lookup 4,ix.lookup 7] = [0,1,1] := by
  decide
