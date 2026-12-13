import crates.pack.src.v4.matching

open PackMatching

theorem origin_and_graph :
    let row : Row := ⟨7,⟨8,1,2,3⟩,false⟩
    matchesRow { view := .asserted } row = false ∧
    matchesRow { view := .inferred, graph := some 8 } row = true ∧
    matchesRow { view := .closure, graph := some 9 } row = false ∧
    matchesRow { subject := some 1, predicate := some 2, object := some 3 } row = true := by decide
