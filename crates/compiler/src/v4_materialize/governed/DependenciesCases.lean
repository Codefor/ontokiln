import crates.compiler.src.v4_materialize.governed.Dependencies

namespace RuleDependencies.Cases

private def wildcard : Atom := ⟨none, none, none, none⟩
private def pinned : Atom := ⟨none, none, some 7, none⟩
private def other : Atom := ⟨none, none, some 9, none⟩
private def wrongGraph : Atom := ⟨some 2, none, some 7, none⟩
private def graphBody : Atom := ⟨some 1, none, some 7, none⟩

theorem wildcard_and_fixed_heads :
    ((candidates [other, wildcard] pinned).map Atom.predicate) = [none] ∧
    ((candidates [other] wildcard).map Atom.predicate) = [some 9] := by decide

theorem retained_bucket_checks_all_coordinates :
    (candidates [wrongGraph] graphBody).any (fun h => couldFeed h graphBody) = false := by decide

end RuleDependencies.Cases
