/-! A new uncached validation visit is legal only within both configured
limits. The work limit includes the visit about to be executed. -/
namespace ShaclBudget

def Allows (depth maxDepth visits maxVisits : Nat) : Prop :=
  depth ≤ maxDepth ∧ visits + 1 ≤ maxVisits

end ShaclBudget
