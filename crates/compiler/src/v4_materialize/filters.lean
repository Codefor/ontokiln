/-! Semantics of admitted rule term-kind filters. Unknown tags, including the
physical default graph sentinel, are neither IRIs, blank nodes nor literals. -/
namespace MaterializationFilters

inductive Required where
  | iri
  | resource
  | literal

def Holds (required : Required) (tag : Nat) : Prop :=
  match required with
  | .iri => tag = 73
  | .resource => tag = 73 ∨ tag = 66
  | .literal => tag = 76

end MaterializationFilters
