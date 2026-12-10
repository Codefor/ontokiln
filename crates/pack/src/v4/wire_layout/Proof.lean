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

end PackWire
