import Std

/-! The SELECT evaluator supplies ordered rows of bound variables. The
codec supplies the actual byte widths, including the public SPARQL JSON envelope and delimiters. This model does not specify that codec. -/
namespace PublicOutput

def row (keep : Nat → Bool) (bindings : List (Nat × Nat)) : List (Nat × Nat) :=
  bindings.filter (fun binding => keep binding.1)

def rows (keep : Nat → Bool) (bindings : List (List (Nat × Nat))) :=
  bindings.map (row keep)

def deliver (limit header trailer : Nat) (encode : List (Nat × Nat) → Nat)
    (keep : Nat → Bool) (bindings : List (List (Nat × Nat))) : Option Nat :=
  let bytes := header + ((rows keep bindings).map encode).sum + trailer
  if bytes ≤ limit then some bytes else none

theorem binding_exact (keep : Nat → Bool) (bindings : List (Nat × Nat))
    (binding : Nat × Nat) : binding ∈ row keep bindings ↔
    binding ∈ bindings ∧ keep binding.1 = true := by
  simp [row]

theorem preserves_solutions (keep : Nat → Bool) (bindings : List (List (Nat × Nat))) :
    (rows keep bindings).length = bindings.length := by simp [rows]

theorem budget_exact (header trailer : Nat) (encode : List (Nat × Nat) → Nat)
    (keep : Nat → Bool) (bindings : List (List (Nat × Nat))) (limit : Nat) :
    let bytes := header + ((rows keep bindings).map encode).sum + trailer
    deliver limit header trailer encode keep bindings = some bytes ↔ bytes ≤ limit := by
  dsimp
  simp [deliver]

end PublicOutput
