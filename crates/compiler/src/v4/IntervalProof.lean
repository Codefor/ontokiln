import CompilerRust

/-! source_statements reads a singleton for fresh input or the two
adjacent offsets for a grouped row. Both bounds must be representable. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4
open scoped Aeneas
namespace SourceIds.Source

theorem fresh_interval (offsets : Slice U64) (i : Usize) (empty : offsets.val = [])
    (size : i.val < Usize.max) :
    source_ids.interval offsets i ⦃ p => p.1 = i ∧ p.2.val = i.val + 1 ⦄ := by
  unfold source_ids.interval
  simp only [core.slice.Slice.is_empty, Slice.length, empty, List.length_nil, decide_true,
    Aeneas.Std.bind_ok, ↓reduceIte]
  apply Aeneas.Std.WP.spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  intro stop eq
  exact (Aeneas.Std.WP.spec_ok _).mpr ⟨rfl, eq⟩

theorem grouped_interval (offsets : Slice U64) (i : Usize) {lo hi : Nat}
    (start : (offsets.val.map UScalar.val)[i.val]? = some lo)
    (stop : (offsets.val.map UScalar.val)[i.val + 1]? = some hi)
    (order : lo ≤ hi) (fits : hi ≤ Usize.max) :
    source_ids.interval offsets i ⦃ p => p.1.val = lo ∧ p.2.val = hi ⦄ := by
  rw [List.getElem?_map] at start stop
  obtain ⟨x, read, rfl⟩ := Option.map_eq_some_iff.mp start
  obtain ⟨y, last, rfl⟩ := Option.map_eq_some_iff.mp stop
  obtain ⟨bound, rfl⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨bound', rfl⟩ := List.getElem?_eq_some_iff.mp last
  have ne : offsets.val.length ≠ 0 := by omega
  have room : i.val + 1 < Usize.max := Nat.lt_of_lt_of_le bound' offsets.property
  unfold source_ids.interval
  simp only [core.slice.Slice.is_empty, Slice.length, ne, decide_false, Aeneas.Std.bind_ok,
    Bool.false_eq_true, ↓reduceIte]
  apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec offsets i bound)
  rintro _ rfl
  apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .Usize _ (by scalar_tac))
  intro a ha
  apply Aeneas.Std.WP.spec_bind (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  intro j hj
  change j.val = i.val + 1 at hj
  apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec offsets j (by rw [hj]; exact bound'))
  intro y read
  have same : y.val = offsets.val[i.val+1].val := by simp [read, hj]
  apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .Usize y (by scalar_tac))
  intro b hb
  exact (Aeneas.Std.WP.spec_ok _).mpr ⟨ha, hb.trans same⟩

end SourceIds.Source
