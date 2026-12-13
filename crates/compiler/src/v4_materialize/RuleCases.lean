import crates.compiler.src.v4_materialize.rule_ir

/-! Independent expectations for legal RDF positions and stateful rule batches.
The physical default graph is a sentinel, never an RDF constant. -/
namespace RuleIR.Cases

private def positions : Kind → List Place
  | .iri => [.subject, .predicate, .object, .graph]
  | .blank => [.subject, .object, .graph]
  | .literal => [.object]
  | .other => [.object]

theorem position_matrix (p : Place) (k : Kind) :
    Accepts p k ↔ p ∈ positions k := by
  cases p <;> cases k <;> simp [positions, Accepts]

-- Each step must see the next state and retain its original result position.
private def number (i : Nat) (x : Nat) : Except Nat Nat × Nat :=
  if x = 0 then (.error i, i + 1) else (.ok (10 * i + x), i + 1)

theorem state_and_order : batch number 1 [4, 7, 3] = .ok [14, 27, 33] := by rfl

theorem first_failure : batch number 1 [4, 0, 0] = .error 2 := by rfl

end RuleIR.Cases
