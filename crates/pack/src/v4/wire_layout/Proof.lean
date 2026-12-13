import PackWireRust
import crates.pack.src.v4.wire_layout.Spec

open Aeneas Aeneas.Std
open scoped Aeneas

namespace PackWire

/-- The parser's size gate accepts precisely when the wire layout consumes the
observed body. The captured arithmetic neither wraps nor rejects a correct
size because of an intermediate overflow. -/
theorem matches_body_size_correct (terms quads sources strings metadata observed : Usize) :
    ontokiln_pack.v4.wire_layout.matches_body_size terms quads sources strings metadata observed
    ⦃ ok => ok = true ↔
      bodyBytes terms.val quads.val sources.val strings.val metadata.val = observed.val ⦄ := by
  have upper (x : Usize) : x.val < 18446744073709551616 := by
    have h : x.val ≤ Usize.max := by scalar_tac
    rcases Usize.bounds_eq with hsize | hsize <;> rw [hsize] at h <;> scalar_tac
  have ht := upper terms
  have hq := upper quads
  have hs := upper sources
  have hstr := upper strings
  have hm := upper metadata
  have ho := upper observed
  have modWide (v : Usize) : v.val % 340282366920938463463374607431768211456 = v.val :=
    Nat.mod_eq_of_lt (Nat.lt_trans (upper v) (by decide))
  unfold ontokiln_pack.v4.wire_layout.matches_body_size
  step*
  simp_all [bodyBytes, bitmap_bytes_eq, UScalar.eq_equiv, Nat.add_mul]
  omega


/-- info: 'PackWire.matches_body_size_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matches_body_size_correct

/-- The actual reader computes exactly the allowed exclusive endpoint,
including zero-width sections, never wrapping or crossing the body. -/
theorem section_end_correct (start width body : Usize) :
    ontokiln_pack.v4.wire_layout.section_end start width body ⦃ result =>
      SectionEnd start.val width.val body.val (result.map UScalar.val) ⦄ := by
  unfold ontokiln_pack.v4.wire_layout.section_end
  split
  · rename_i past
    rw [Aeneas.Std.WP.spec_ok]
    have no : ¬start.val + width.val ≤ body.val := by scalar_tac
    simp [SectionEnd, no]
  · rename_i inside
    step as ⟨available, avail⟩
    split
    · rename_i over
      rw [Aeneas.Std.WP.spec_ok]
      have no : ¬start.val + width.val ≤ body.val := by scalar_tac
      simp [SectionEnd, no]
    · rename_i enough
      step as ⟨endPos, he⟩
      have yes : start.val + width.val ≤ body.val := by scalar_tac
      simp [SectionEnd, yes, he]

/-- info: 'PackWire.section_end_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms section_end_correct

end PackWire
