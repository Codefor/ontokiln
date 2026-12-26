import src.engine.ContractDecisions

namespace ContractDecisions.Cases

theorem profiles_exact : profiles.length = 4 ∧ "no-rules-v1" ∈ profiles ∧ "owl-full" ∉ profiles := by decide
theorem duplicate_id : validDocument "a" ["b"] = true ∧ validDocument "a" ["a"] = false := by decide
theorem cross_type : selected true true = true ∧ selected true false = false := by decide
theorem single_image : inspect (fun n : Nat => some (n + 1)) (· * 2) 3 = some (4, 6) := by decide
theorem empty_inventory : inventory 1 64 true = true ∧ inventory 0 64 true = false := by decide
theorem external_io : localRead true false false false = true ∧ localRead false true false true = false := by decide
theorem wrong_width : acceptsTable 2 2 true [2, 2] = true ∧ acceptsTable 2 2 true [2, 1] = false := by decide
theorem reserved_write : allowDerived (some 1) 1 = false ∧ allowDerived none 1 = true := by decide
theorem sibling : followSibling true true = true ∧ followSibling true false = false := by decide
theorem byte_order :
    violationOrder [92, 34] [92, 92] = .lt ∧
    violationOrder [65] [65, 92] = .lt ∧
    violationOrder [65] [65] = .eq ∧
    violationOrder [1, 3] [1, 2] = .gt := by decide
theorem wrong_value : sameEdge 1 2 3 1 2 4 = false ∧ sameEdge 1 2 3 1 2 3 = true := by decide
theorem exact_cap : overBudget 2 3 = false ∧ overBudget 3 3 = true := by decide
theorem disconnected : allUsed 3 [0] = false ∧ allUsed 3 [0, 1] = true := by decide
theorem completions : worldBudget 3 2 6 = true ∧ worldBudget 3 2 5 = false := by decide
theorem changed_base : reusable true true true false = false ∧ reusable true true true true = true := by decide
theorem lost_duplicate : removalCount 2 1 = 1 ∧ removalCount 1 2 = 0 := by decide

theorem list_branch : oneListEdge 1 = true ∧ oneListEdge 2 = false := by decide
theorem include_subject : visitPair true false = true ∧ visitPair false false = false := by decide
theorem sticky_stop : firstFailure none 1 = some 1 ∧ firstFailure (some 1) 2 = some 1 := by decide
theorem reordered_recipe : consistent false false = false ∧ consistent false true = true := by decide
theorem duplicate_axis : domainOK 2 1 = false ∧ domainOK 2 2 = true := by decide
theorem promotion : lostFact (some false) (some true) = false ∧ lostFact (some true) none = true := by decide

end ContractDecisions.Cases
