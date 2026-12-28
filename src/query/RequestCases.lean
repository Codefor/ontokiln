import src.query.request

namespace Request.Cases

private def allowed : Mode → List Kind
  | .publicQuery => [.select, .ask]
  | .selectOnly => [.select]
  | .derived => [.select, .construct]

theorem admission_matrix (m : Mode) (k : Kind) (ds : Bool) :
    accepted m k ds ↔ (if ds then False else k ∈ allowed m) := by
  cases m <;> cases k <;> cases ds <;> simp [accepted, allowed]

theorem focus_plan :
    focusPlan (some .select) (fun _ => none) = some .select ∧
    focusPlan (some .ask) (fun _ => some .select) = none ∧
    focusPlan none (fun _ => some .select) = some .select ∧
    focusPlan none (fun _ => none) = none := by decide

-- No restriction on other columns. The predicate observes the public projection.
theorem projection (cols : String → Bool) :
    derivedColumns cols ↔ cols "s" = true ∧ cols "p" = true ∧ cols "o" = true := by
  simp [derivedColumns]

end Request.Cases

namespace Request.Cases

-- The second '<' starts <urn:a>, so the comparison must not hide $this.
theorem compact_filter :
    iriEnd 0 [50, 38, 38, 36, 116, 104, 105, 115, 61, 60, 117, 114, 110, 58, 97, 62] = none ∧
    iriEnd 0 [117, 114, 110, 58, 97, 62] = some 5 := by decide

theorem comment_breaks : commentEnd 13 ∧ commentEnd 10 ∧ ¬commentEnd 32 := by
  simp [commentEnd]

theorem binding_index_boundary :
    (¬ bindingIndexAllowed 4096 1) ∧ (¬ bindingIndexAllowed 63 80) ∧
    (¬ bindingIndexAllowed 80 63) ∧ bindingIndexAllowed 64 64 := by
  simp [bindingIndexAllowed]

end Request.Cases
