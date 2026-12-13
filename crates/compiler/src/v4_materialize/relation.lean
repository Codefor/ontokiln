/-! Extensional relation-index specification. A bucket is the list of row
positions with the specified key, in insertion order and with no omissions.
The four maps may use any implementation that implements empty, get, and
per-key append as specified by this sequence of row positions. -/
namespace RuleRelation

def expected {Quad Key : Type} [DecidableEq Key] (project : Quad → Key) (key : Key)
    (rows : List Quad) (first : Nat := 0) : List Nat :=
  rows.zipIdx first |>.filterMap (fun (q, i) => if project q = key then some i else none)

theorem append_row {Quad Key : Type} [DecidableEq Key] (project : Quad → Key)
    (key : Key) (rows : List Quad) (quad : Quad) :
    expected project key (rows ++ [quad]) =
      expected project key rows ++ (if project quad = key then [rows.length] else []) := by
  by_cases same : project quad = key <;>
    simp [expected, List.zipIdx_append, same]

theorem expected_mem {Quad Key : Type} [DecidableEq Key] (project : Quad → Key)
    (key : Key) (rows : List Quad) (i : Nat) :
    i ∈ expected project key rows ↔ ∃ q, rows[i]? = some q ∧ project q = key := by
  simp only [expected, List.mem_filterMap]
  constructor
  · rintro ⟨⟨q, j⟩, present, selected⟩
    by_cases eq : project q = key
    · simp [eq] at selected
      subst j
      exact ⟨q, List.mk_mem_zipIdx_iff_getElem?.mp present, eq⟩
    · simp [eq] at selected
  · rintro ⟨q, atRow, eq⟩
    exact ⟨(q, i), List.mk_mem_zipIdx_iff_getElem?.mpr atRow, by simp [eq]⟩

end RuleRelation
