import src.artifact.StreamBinding

namespace ManifestBinding.Stream.Cases

private def parse (body : List Nat) : Option (Nat × Nat) :=
  match body with
  | [value] => some (42, value)
  | _ => none

theorem second_pass : load id parse [4] [9] ⟨2, [4, 5], 9⟩ = none := by decide
theorem same_pass : load id parse [4] [9] ⟨2, [4, 9], 9⟩ = some 42 := by decide
theorem wrong_metadata : load id parse [4] [9] ⟨2, [4, 9], 5⟩ = none := by decide

end ManifestBinding.Stream.Cases
