import src.shacl.path

namespace ShapePath.PlanCases

theorem memoized :
    readPlan (some (some "p/q")) (fun _ => .error 7) = .ok (some "p/q") ∧
    readPlan (some none) (fun _ => .error 7) = (.ok none : Except Nat (Option String)) ∧
    readPlan none (fun _ => (.error 7 : Except Nat (Option String))) = .error 7 := by
  exact ⟨rfl, rfl, rfl⟩

end ShapePath.PlanCases
