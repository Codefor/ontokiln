import BlankScopeRust
import crates.compiler.src.v4.blank_scope.Spec

open Aeneas Aeneas.Std ontokiln_compiler.v4
open scoped Aeneas

namespace BlankScope.Source

abbrev Buffer := alloc.vec.Vec U8

private theorem decimal_correct (out : Buffer) (value : Usize)
    (capacity : out.val.length + value.val / 9 + 1 ≤ Usize.max) :
    blank_scope.decimal out value ⦃ result =>
      ∃ digits : List U8, result.val = out.val ++ digits ∧
        digits.length ≤ value.val / 9 + 1 ∧ Decimal value.val (digits.map UScalar.val) ⦄ := by
  rw [blank_scope.decimal.eq_def]
  have grow :
      (if value >= 10#usize then do
        let quotient ← value / 10#usize
        blank_scope.decimal out quotient
       else Result.ok out) ⦃ result =>
      ∃ previous : List U8, result.val = out.val ++ previous ∧
        (if value.val ≥ 10 then previous.length ≤ (value.val / 10) / 9 + 1
         else previous = []) ∧ decode (previous.map UScalar.val) = value.val / 10 ∧
        (∀ b ∈ previous, digit b.val) ⦄ := by
    split
    · rename_i large
      have lower : 10 ≤ value.val := by scalar_tac
      step as ⟨quotient, quotientEq⟩
      apply Aeneas.Std.WP.spec_mono (decimal_correct out quotient (by omega))
      rintro x ⟨digits, eq, len, dec⟩
      refine ⟨digits, eq, by simpa [lower, quotientEq] using len,
        dec.correct.trans quotientEq, ?_⟩
      intro b belongs
      exact dec.digits _ (List.mem_map.mpr ⟨b, belongs, rfl⟩)
    · rename_i small
      have upper : value.val < 10 := by scalar_tac
      have zero : value.val / 10 = 0 := by omega
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨[], by simp, by simp [Nat.not_le_of_lt upper], by simp [decode, zero], by simp⟩
  apply Aeneas.Std.WP.spec_bind grow
  rintro previousOut ⟨digits, list, bound, val, validDigits⟩
  have size : previousOut.val.length < Usize.max := by
    rw [list, List.length_append]
    split at bound
    · omega
    · simp [bound]; omega
  step as ⟨remainder, remainderEq⟩
  have digitRoom : remainder.val < 10 := by omega
  apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .U8 remainder (by scalar_tac))
  intro b rb
  step as ⟨d, added⟩
  apply Aeneas.Std.WP.spec_mono (alloc.vec.Vec.push_spec previousOut d size)
  intro written appended
  refine ⟨digits ++ [d], by simp [appended, list, List.append_assoc], ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton]
    split at bound
    · omega
    · simp [bound]
  · simp only [List.map_append, List.map_singleton]
    refine ⟨by simp, ?_, ?_⟩
    · intro c h
      rcases List.mem_append.mp h with before | current
      · obtain ⟨byte, present, rfl⟩ := List.mem_map.mp before
        exact validDigits byte present
      · rw [List.mem_singleton.mp current]
        unfold digit
        scalar_tac
    · rw [decode_append, val]
      scalar_tac
termination_by value.val
decreasing_by scalar_decr_tac

theorem source_number_correct (offset index : Usize) (room : offset.val + index.val ≤ Usize.max) :
    blank_scope.source_number offset index ⦃ number => number.val = offset.val + index.val ⦄ := by
  unfold blank_scope.source_number
  step as ⟨result, resultEq⟩
  exact resultEq

theorem label_correct (document ordinal : Usize) :
    blank_scope.label document ordinal ⦃ result =>
      Label document.val ordinal.val (result.val.map UScalar.val) ⦄ := by
  unfold blank_scope.label
  have dBound : document.val ≤ Usize.max := by scalar_tac
  have oBound : ordinal.val ≤ Usize.max := by scalar_tac
  have minSize : 16 ≤ Usize.max := by scalar_tac
  let initial := alloc.vec.Vec.new U8
  apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec initial 102#u8 (by
    have zero : initial.val = [] := rfl
    rw [zero]; simp only [List.length_nil]; omega))
  intro before left
  have leftByte : before.val = [102#u8] := left
  apply Aeneas.Std.WP.spec_bind (decimal_correct before document (by rw [leftByte]; simp only [List.length_singleton]; omega))
  rintro middle ⟨digits, middleEq, len, doc⟩
  have space : middle.val.length < Usize.max := by
    rw [middleEq, leftByte, List.length_append]
    simp only [List.length_singleton]
    omega
  apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec middle 110#u8 space)
  intro delimiter sep
  apply Aeneas.Std.WP.spec_mono (decimal_correct delimiter ordinal (by
    rw [sep, middleEq, leftByte]
    simp only [List.length_append, List.length_singleton]
    omega))
  rintro result ⟨last, resultEq, _, ord⟩
  refine ⟨digits.map UScalar.val, last.map UScalar.val, doc, ord, ?_⟩
  simp only [resultEq, sep, middleEq, leftByte, List.cons_append, List.nil_append, List.append_assoc,
    List.map_cons, List.map_append]
  rfl

theorem label_ascii (document ordinal : Usize) :
    blank_scope.label document ordinal ⦃ result => ∀ b ∈ result.val, b.val < 128 ⦄ := by
  apply Aeneas.Std.WP.spec_mono (label_correct document ordinal)
  rintro r ⟨a, z, left, right, eq⟩ b existsAt
  have belongs : b.val ∈ r.val.map UScalar.val := List.mem_map.mpr ⟨b, existsAt, rfl⟩
  rw [eq] at belongs
  rcases List.mem_cons.mp belongs with first | rest
  · omega
  · rcases List.mem_append.mp rest with l | r
    · have h := (left.digits _ l).2
      omega
    · rcases List.mem_cons.mp r with middle | r
      · omega
      · have h := (right.digits _ r).2
        omega

/-- info: 'BlankScope.Source.label_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms label_correct

/-- info: 'BlankScope.Source.label_ascii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms label_ascii

/-- info: 'BlankScope.Source.source_number_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms source_number_correct

end BlankScope.Source
