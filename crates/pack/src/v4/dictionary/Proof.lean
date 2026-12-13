import DictionaryRust
import crates.pack.src.v4.dictionary.Spec

open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas
namespace PackDictionary

private theorem spelling_loop (stored emitted : Slice U8) (i : Usize)
    (sameLength : stored.val.length = emitted.val.length) :
    dictionary.canonical_spelling_loop stored emitted i ⦃ ok =>
      ok = true ↔ stored.val.drop i.val = emitted.val.drop i.val ⦄ := by
  rw [dictionary.canonical_spelling_loop.eq_def]
  dsimp only
  split
  · rename_i pending
    have inStored : i.val < stored.val.length := by scalar_tac
    have inEmitted : i.val < emitted.val.length := sameLength ▸ inStored
    have left := List.drop_eq_getElem_cons inStored
    have right := List.drop_eq_getElem_cons inEmitted
    rw [left, right]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec stored i inStored)
    intro s hs
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec emitted i inEmitted)
    intro e he
    rw [← hs, ← he]
    split
    · rename_i differs
      have ne : s ≠ e := by simpa using differs
      simp [ne]
    · rename_i agrees
      have eq : s = e := by simpa [bne, UScalar.eq_equiv] using agrees
      step as ⟨next, hn⟩
      apply Aeneas.Std.WP.spec_mono (spelling_loop stored emitted next sameLength)
      intro ok post
      rw [hn] at post
      simpa [eq] using post
  · rename_i done
    have empty : stored.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le empty, List.drop_of_length_le (sameLength ▸ empty)]
    simp
termination_by stored.val.length - i.val
decreasing_by scalar_decr_tac

theorem canonical_spelling_correct (stored emitted : Slice U8) :
    dictionary.canonical_spelling stored emitted ⦃ ok =>
      ok = true ↔ Canonical stored.val emitted.val ⦄ := by
  unfold dictionary.canonical_spelling
  dsimp only
  split
  · rename_i differs
    have ne : stored.val.length ≠ emitted.val.length := by
      simpa [UScalar.eq_equiv] using differs
    have no : stored.val ≠ emitted.val := fun h => ne (congrArg List.length h)
    simp [Canonical, no]
  · rename_i same
    have len : stored.val.length = emitted.val.length := by
      simpa [bne, UScalar.eq_equiv] using same
    simpa [Canonical] using spelling_loop stored emitted 0#usize len

/-- The production admission test establishes the premise required by
term lookup, conditional on the parser and formatter supplying the same term. -/
theorem lookup_key_on_acceptance {Term : Type} (emit : Term → Slice U8)
    (stored : Slice U8) (parsed queried : Term) (sameTerm : parsed = queried) :
    dictionary.canonical_spelling stored (emit parsed) ⦃ ok =>
      ok = true → stored.val = (emit queried).val ⦄ := by
  apply Aeneas.Std.WP.spec_mono (canonical_spelling_correct stored (emit parsed))
  intro ok h yes
  exact key_for_equal_term (fun t => (emit t).val) parsed queried stored.val (h.mp yes) sameTerm

/-- info: 'PackDictionary.canonical_spelling_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms canonical_spelling_correct

/-- info: 'PackDictionary.lookup_key_on_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lookup_key_on_acceptance

end PackDictionary
