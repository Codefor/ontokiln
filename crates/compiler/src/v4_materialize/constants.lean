import Std

/-! Normalized rules contribute every named constant in a head or body
position, once. None denotes either a variable or the physical default.
The old dictionary need only cover the seed. -/
namespace RuleConstants

def needed (old : List String) (rows : List (List (Option String))) (s : String) : Prop :=
  s ∉ old ∧ some s ∈ rows.flatten

instance (old rows s) : Decidable (needed old rows s) := by unfold needed; infer_instance

end RuleConstants
