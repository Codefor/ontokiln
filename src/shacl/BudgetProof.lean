import ShaclRust
import src.shacl.budget

open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas

namespace ShaclBudget

theorem admission_exact (depth maxDepth visits maxVisits : Usize) :
    budget.admit depth maxDepth visits maxVisits ⦃ admission =>
      match admission with
      | .DepthExceeded => maxDepth.val < depth.val
      | .WorkExceeded => depth.val ≤ maxDepth.val ∧ maxVisits.val ≤ visits.val
      | .Visit next => Allows depth.val maxDepth.val visits.val maxVisits.val ∧
          next.val = visits.val + 1 ⦄ := by
  unfold budget.admit
  split
  · rename_i over
    rw [Aeneas.Std.WP.spec_ok]
    scalar_tac
  · rename_i within
    split
    · rename_i used
      rw [Aeneas.Std.WP.spec_ok]
      constructor <;> scalar_tac
    · rename_i space
      step as ⟨next, nextEq⟩
      unfold Allows
      refine ⟨⟨?_, ?_⟩, nextEq⟩ <;> scalar_tac

/-- info: 'ShaclBudget.admission_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms admission_exact

end ShaclBudget
