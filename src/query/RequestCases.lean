import src.query.request

namespace Request.Cases

private def allowed : Mode → List Kind
  | .publicQuery => [.select, .ask]
  | .selectOnly => [.select]
  | .derived => [.select, .construct]

theorem admission_matrix (m : Mode) (k : Kind) (ds : Bool) :
    accepted m k ds ↔ (if ds then False else k ∈ allowed m) := by
  cases m <;> cases k <;> cases ds <;> simp [accepted, allowed]

-- No restriction on other columns. The predicate observes the public projection.
theorem projection (cols : String → Bool) :
    derivedColumns cols ↔ cols "s" = true ∧ cols "p" = true ∧ cols "o" = true := by
  simp [derivedColumns]

end Request.Cases
