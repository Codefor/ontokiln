import crates.pack.src.v4.matching_kernel.Proof

/-! The builder and loader agree on where each logical assertion flag is
stored. The check rejects bytes outside the canonical padded encoding. -/

open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas

namespace AssertionBitmap

def byteCount (rows : Nat) : Nat := (rows + 7) / 8

def flag (flags : Slice Bool) (i : Nat) : Bool := flags.val[i]?.getD false

def Encoded (flags : Slice Bool) (bytes : List U8) (count : Nat) : Prop :=
  bytes.length = count ∧ ∀ i : Nat, ∀ hi : i < bytes.length, ∀ j < 8,
    bytes[i].bv.getLsbD j = flag flags (8 * i + j)

def PaddingClear (bytes : List U8) (rows : Nat) : Prop :=
  ∀ j, rows % 8 ≤ j → j < 8 → (bytes.getLast?.getD 0#u8).bv.getLsbD j = false

def Canonical (bytes : List U8) (rows : Nat) : Prop :=
  bytes.length = byteCount rows ∧ (rows % 8 = 0 ∨ PaddingClear bytes rows)

theorem bytes_for_correct (rows : Usize) :
    bitmap.bytes_for rows ⦃ result => result.val = byteCount rows.val ⦄ := by
  unfold bitmap.bytes_for
  step as ⟨whole, div⟩
  step as ⟨rem, mod⟩
  split
  · rename_i zero
    rw [Aeneas.Std.WP.spec_ok]
    unfold byteCount
    scalar_tac
  · rename_i notZero
    step as ⟨sum, added⟩
    unfold byteCount
    scalar_tac

private theorem write_bit (before : U8) (bit : U32) (room : bit.val < 8) :
    (do
      let mask ← 1#u8 <<< bit
      Result.ok (before ||| mask)) ⦃ after =>
      ∀ j, j < 8 → after.bv.getLsbD j = (before.bv.getLsbD j || decide (j = bit.val)) ⦄ := by
  step as ⟨mask, shifted⟩
  rename_i bits
  intro j fit
  simp only [UScalar.bv_or, BitVec.getLsbD_or, bits]
  congr 1
  by_cases here : j = bit.val
  · subst j
    simp [room]
  · by_cases below : j < bit.val
    · simp [BitVec.getLsbD_shiftLeft, here, below]
    · have notZero : j - bit.val ≠ 0 := by omega
      simp [BitVec.getLsbD_shiftLeft, here, notZero]

private theorem pack_byte_loop_correct (flags : Slice Bool) (out : U8)
    (cursor : Usize) (bit : U32) (start : Nat) (progress : cursor.val = start + bit.val)
    (fixedBits : ∀ j, j < 8 → out.bv.getLsbD j = if j < bit.val then flag flags (start + j) else false) :
    bitmap.pack_byte_loop flags out cursor bit ⦃ byte =>
      ∀ j, j < 8 → byte.bv.getLsbD j = flag flags (start + j) ⦄ := by
  rw [bitmap.pack_byte_loop.eq_def]
  dsimp only
  split
  · rename_i bitRoom
    have small : bit.val < 8 := by scalar_tac
    split
    · rename_i inside
      have fit : cursor.val < flags.val.length := by scalar_tac
      apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec flags cursor fit)
      intro chosen read
      have chosenEq : chosen = flag flags (start + bit.val) := by
        simp [flag, ← progress, List.getElem?_eq_getElem fit, read]
      have set :
          (if chosen then (do let mask ← 1#u8 <<< bit; Result.ok (out ||| mask))
            else Result.ok out) ⦃ b =>
            ∀ j, j < 8 → b.bv.getLsbD j = if j < bit.val + 1 then flag flags (start + j) else false ⦄ := by
        cases chosen with
        | false =>
          simp only [Bool.false_eq_true, ite_false, Aeneas.Std.WP.spec_ok]
          intro j ok
          rw [fixedBits j ok]
          by_cases here : j = bit.val
          · subst j
            simp [← chosenEq]
          · have same : j < bit.val ↔ j < bit.val + 1 := by omega
            simp [same]
        | true =>
          simp only [ite_true]
          apply Aeneas.Std.WP.spec_mono (write_bit out bit small)
          intro byte mask j ok
          rw [mask j ok, fixedBits j ok]
          by_cases here : j = bit.val
          · subst j
            simp [← chosenEq]
          · have same : j < bit.val ↔ j < bit.val + 1 := by omega
            simp only [here, decide_false, Bool.or_false, same]
      apply Aeneas.Std.WP.spec_bind set
      intro result invariant
      step as ⟨next, advance⟩
      step as ⟨b, shift⟩
      exact pack_byte_loop_correct flags result next b start (by omega)
        (by simpa [shift] using invariant)
    · rename_i outside
      rw [Aeneas.Std.WP.spec_ok]
      intro j room
      rw [fixedBits j room]
      split
      · rfl
      · rename_i past
        have none : flags.val.length ≤ start + j := by scalar_tac
        simp [flag, List.getElem?_eq_none none]
  · rename_i finished
    rw [Aeneas.Std.WP.spec_ok]
    intro j room
    have seen : j < bit.val := by scalar_tac
    simp [fixedBits j room, seen]
termination_by 8 - bit.val
decreasing_by scalar_decr_tac

private theorem pack_byte_correct (flags : Slice Bool) (start : Usize) :
    bitmap.pack_byte flags start ⦃ byte => ∀ j, j < 8 → byte.bv.getLsbD j = flag flags (start.val + j) ⦄ := by
  unfold bitmap.pack_byte
  have zero : (0#u32).val = 0 := by decide
  apply pack_byte_loop_correct flags 0#u8 start 0#u32 start.val
  · simp [zero]
  · intro j _
    simp [zero]

private theorem build_loop_correct (flags : Slice Bool) (count i : Usize)
    (bytes : alloc.vec.Vec U8) (num : count.val = byteCount flags.val.length)
    (already : Encoded flags bytes.val i.val) (upper : i.val ≤ count.val) :
    bitmap.build_loop flags count bytes i ⦃ result => Encoded flags result.val count.val ⦄ := by
  rw [bitmap.build_loop.eq_def]
  split
  · rename_i more
    have fits : i.val < count.val := by scalar_tac
    have enough : 8 * i.val < flags.val.length := by unfold byteCount at num; omega
    step as ⟨start, startEq⟩
    apply Aeneas.Std.WP.spec_bind (pack_byte_correct flags start)
    intro byte exactByte
    apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec bytes byte (by rw [already.1]; scalar_tac))
    intro after pushed
    step as ⟨next, progressed⟩
    apply build_loop_correct flags count next after num _ (by omega)
    refine ⟨by rw [pushed, List.length_append, already.1, progressed]; rfl, ?_⟩
    intro pos existsAt bit fitsBit
    by_cases older : pos < bytes.val.length
    · have preserved : after.val[pos] = bytes.val[pos] := by
        simp [pushed, List.getElem_append_left older]
      rw [preserved]
      exact already.2 pos older bit fitsBit
    · have last : pos = bytes.val.length := by
        have h : after.val.length = bytes.val.length + 1 := by simp [pushed]
        omega
      have current : after.val[pos] = byte := by
        simp [pushed, last]
      rw [current]
      have base : start.val = 8 * pos := by rw [last, already.1]; scalar_tac
      simp [exactByte bit fitsBit, base]
  · rename_i done
    have same : i.val = count.val := by scalar_tac
    rw [Aeneas.Std.WP.spec_ok, ← same]
    exact already
termination_by count.val - i.val
decreasing_by scalar_decr_tac

theorem build_correct (flags : Slice Bool) :
    bitmap.build flags ⦃ bytes => Encoded flags bytes.val (byteCount flags.val.length) ⦄ := by
  unfold bitmap.build
  apply Aeneas.Std.WP.spec_bind (bytes_for_correct (Slice.len flags))
  intro count num
  change count.val = byteCount flags.val.length at num
  rw [← num]
  apply build_loop_correct flags count 0#usize _ num
  · refine ⟨rfl, ?_⟩
    intro i h
    simp [alloc.vec.Vec.with_capacity] at h
  · scalar_tac

private theorem high_bits (byte shifted : U8) (rem : Nat) (h : shifted.bv = byte.bv >>> rem) :
    shifted = 0#u8 ↔ ∀ j, rem ≤ j → j < 8 → byte.bv.getLsbD j = false := by
  constructor
  · intro zero j lower upper
    have bits := congrArg (fun (v : BitVec 8) => v.getLsbD (j - rem)) h.symm
    have restored : rem + (j - rem) = j := by omega
    simpa [zero, restored] using bits
  · intro clean
    apply (UScalar.eq_equiv_bv_eq _ _).mpr
    apply BitVec.eq_of_getLsbD_eq
    intro j limit
    change shifted.bv.getLsbD j = (0 : BitVec 8).getLsbD j
    rw [h, BitVec.getLsbD_ushiftRight]
    by_cases fits : rem + j < 8
    · simp [clean _ (by omega) fits]
    · rw [BitVec.getLsbD_of_ge byte.bv (rem + j) (by omega : 8 ≤ rem + j)]; simp

theorem check_correct (bytes : Slice U8) (rows : Usize) :
    bitmap.check bytes rows ⦃ status => status = .Valid ↔ Canonical bytes.val rows.val ⦄ := by
  unfold bitmap.check Canonical
  apply Aeneas.Std.WP.spec_bind (bytes_for_correct rows)
  intro count num
  dsimp only
  split
  · rename_i wrong
    have bad : bytes.val.length ≠ byteCount rows.val := by scalar_tac
    simp [bad]
  · rename_i rightSize
    have size : bytes.val.length = byteCount rows.val := by scalar_tac
    simp only [size, true_and]
    step as ⟨rem, remEq⟩
    split
    · rename_i leftover
      have nonzero : rows.val % 8 ≠ 0 := by scalar_tac
      simp only [nonzero, false_or]
      have pos : 1 ≤ count.val := by unfold byteCount at num; omega
      step as ⟨last, lastEq⟩
      have fits : last.val < bytes.val.length := by scalar_tac
      apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec bytes last fits)
      intro byte read
      have atEnd : bytes.val.getLast?.getD 0#u8 = byte := by
        have atLast : bytes.val.length - 1 = last.val := by omega
        simp only [List.getLast?_eq_getElem?, atLast, List.getElem?_eq_getElem fits, ← read, Option.getD_some]
      step as ⟨shifted, val⟩
      rename_i bits
      have cleans : shifted = 0#u8 ↔ PaddingClear bytes.val rows.val := by
        rw [PaddingClear, atEnd, ← remEq]
        exact high_bits byte shifted _ bits
      by_cases zero : shifted = 0#u8 <;> simp [zero, ← cleans]
    · rename_i fits
      have zero : rows.val % 8 = 0 := by scalar_tac
      simp [zero]

/-- Bit numbering used by matching recovers every supplied flag. The
default false is also preserved beyond the supplied rows. -/
theorem generated_flags (flags : Slice Bool) (byteSlice : Slice U8)
    (encoded : Encoded flags byteSlice.val (byteCount flags.val.length)) (row : Nat) :
    PackMatching.Source.declared byteSlice row = flag flags row := by
  unfold PackMatching.Source.declared
  by_cases fits : row / 8 < byteSlice.val.length
  · have bit : row % 8 < 8 := Nat.mod_lt _ (by decide)
    have pos : 8 * (row / 8) + row % 8 = row := by omega
    simpa only [List.getElem?_eq_getElem fits, Option.getD_some, pos] using
      encoded.2 (row / 8) fits (row % 8) bit
  · have absent : flags.val.length ≤ row := by
      have h := encoded.1
      unfold byteCount at h
      omega
    simp only [List.getElem?_eq_none (by omega : byteSlice.val.length ≤ row / 8), Option.getD_none,
      flag, List.getElem?_eq_none absent]
    change (0 : BitVec 8).getLsbD _ = false
    simp

theorem generated_canonical (flags : Slice Bool) (bytes : List U8)
    (encoded : Encoded flags bytes (byteCount flags.val.length)) :
    Canonical bytes flags.val.length := by
  refine ⟨encoded.1, ?_⟩
  by_cases aligned : flags.val.length % 8 = 0
  · exact .inl aligned
  · refine .inr ?_
    intro j lower upper
    have length := encoded.1
    unfold byteCount at length
    have lastPresent : bytes.length - 1 < bytes.length := by omega
    have outside : flags.val.length ≤ 8 * (bytes.length - 1) + j := by omega
    simpa only [List.getLast?_eq_getElem?, List.getElem?_eq_getElem lastPresent,
      Option.getD_some, flag, List.getElem?_eq_none outside, Option.getD_none] using
      encoded.2 (bytes.length - 1) lastPresent j upper

/-- info: 'AssertionBitmap.build_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms build_correct

/-- info: 'AssertionBitmap.generated_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms generated_flags

/-- info: 'AssertionBitmap.generated_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms generated_canonical

/-- info: 'AssertionBitmap.check_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_correct

end AssertionBitmap
