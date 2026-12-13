import crates.pack.src.v4.matching_kernel.Proof

/-! Acceptance of the actual Pack provenance validator is equivalent to the
CSR layout contract and to the local constraints on each row's sources. -/

open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas

namespace PackProvenance

def offset (offsets : Slice U64) (i : Nat) : Nat :=
  ((offsets.val[i]?).getD 0#u64).val

def document (ids : Slice U32) (i : Nat) : Nat :=
  ((ids.val[i]?).getD 0#u32).val

def Entries (ids : Slice U32) (lo hi docs cursor : Nat) : Prop :=
  ∀ i, cursor ≤ i → i < hi → document ids i < docs ∧
    (lo < i → document ids (i - 1) < document ids i)

def Row (offsets : Slice U64) (ids : Slice U32) (asserted : Slice U8) (docs row : Nat) : Prop :=
  let lo := offset offsets row
  let hi := offset offsets (row + 1)
  lo ≤ hi ∧ hi ≤ ids.val.length ∧
    (lo = hi ∨ PackMatching.Source.declared asserted row = true) ∧
    Entries ids lo hi docs lo

def Shape (offsets : Slice U64) (ids : Slice U32) (rows : Nat) : Prop :=
  offsets.val.length = rows + 1 ∧ offset offsets 0 = 0 ∧
    offset offsets rows = ids.val.length

def Valid (offsets : Slice U64) (ids : Slice U32) (asserted : Slice U8) (docs rows : Nat) : Prop :=
  Shape offsets ids rows ∧ ∀ row, row < rows → Row offsets ids asserted docs row

private theorem doc_read (ids : Slice U32) (i : Usize) (fit : i.val < ids.val.length) :
    Slice.index_usize ids i ⦃ x => x.val = document ids i.val ⦄ := by
  apply Aeneas.Std.WP.spec_mono (Slice.index_usize_spec ids i fit)
  intro x read
  simp [document, List.getElem?_eq_getElem fit, read]

private theorem offset_read (offsets : Slice U64) (i : Usize) (fit : i.val < offsets.val.length) :
    Slice.index_usize offsets i ⦃ x => x.val = offset offsets i.val ⦄ := by
  apply Aeneas.Std.WP.spec_mono (Slice.index_usize_spec offsets i fit)
  intro x read
  simp [offset, List.getElem?_eq_getElem fit, read]

private theorem check_row_loop_correct (ids : Slice U32) (lo hi docs cursor : Usize)
    (safe : hi.val ≤ ids.val.length) :
    provenance.check_row_loop ids lo hi docs cursor ⦃ r =>
      r = .Valid ↔ Entries ids lo.val hi.val docs.val cursor.val ⦄ := by
  rw [provenance.check_row_loop.eq_def]
  split
  · rename_i more
    have atRow : cursor.val < hi.val := by scalar_tac
    apply Aeneas.Std.WP.spec_bind (doc_read ids cursor (by omega))
    intro id read
    apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .Usize id (by scalar_tac))
    intro printed casted
    split
    · rename_i bad
      have invalid : ¬ document ids cursor.val < docs.val := by scalar_tac
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨(fun no => by cases no), fun hs => (invalid (hs _ (Nat.le_refl _) atRow).1).elim⟩
    · rename_i admitted
      have idOk : document ids cursor.val < docs.val := by scalar_tac
      have resume (order : lo.val < cursor.val →
          document ids (cursor.val - 1) < document ids cursor.val) :
          (do
            let next ← cursor + 1#usize
            provenance.check_row_loop ids lo hi docs next) ⦃ r =>
            r = .Valid ↔ Entries ids lo.val hi.val docs.val cursor.val ⦄ := by
        step as ⟨next, progressed⟩
        apply Aeneas.Std.WP.spec_mono (check_row_loop_correct ids lo hi docs next safe)
        intro r trail
        rw [trail]
        constructor
        · intro tail i lower upper
          by_cases same : i = cursor.val
          · subst i
            exact ⟨idOk, order⟩
          · exact tail i (by omega) upper
        · intro full i lower upper
          exact full i (by omega) upper
      split
      · rename_i afterFirst
        have lower : lo.val < cursor.val := by scalar_tac
        step as ⟨prior, sub⟩
        apply Aeneas.Std.WP.spec_bind (doc_read ids prior (by omega))
        intro before previous
        split
        · rename_i bad
          have invalid : ¬ document ids (cursor.val - 1) < document ids cursor.val := by scalar_tac
          rw [Aeneas.Std.WP.spec_ok]
          exact ⟨(fun no => by cases no), fun hs => (invalid ((hs _ (Nat.le_refl _) atRow).2 lower)).elim⟩
        · rename_i good
          exact resume (fun _ => by scalar_tac)
      · rename_i first
        exact resume (fun h => (by scalar_tac : False).elim)
  · rename_i done
    rw [Aeneas.Std.WP.spec_ok]
    exact ⟨fun _ _ _ _ => by scalar_tac, fun _ => rfl⟩
termination_by hi.val - cursor.val
decreasing_by scalar_decr_tac

private theorem check_entry_correct (offsets : Slice U64) (ids : Slice U32) (asserted : Slice U8)
    (row docs : Usize) (endPos : U64) (endOk : endPos.val = ids.val.length)
    (fit : row.val + 1 < offsets.val.length) :
    provenance.check_entry offsets ids asserted row endPos docs ⦃ r =>
      r = .Valid ↔ Row offsets ids asserted docs.val row.val ⦄ := by
  unfold provenance.check_entry Row
  apply Aeneas.Std.WP.spec_bind (offset_read offsets row (by omega))
  intro lo first
  step as ⟨next, advance⟩
  apply Aeneas.Std.WP.spec_bind (offset_read offsets next (by omega))
  intro hi second
  rw [← advance, ← first, ← second]
  split
  · rename_i reverse
    have bad : ¬ lo.val ≤ hi.val := by scalar_tac
    simp [bad]
  · rename_i ordered
    have normal : lo.val ≤ hi.val := by scalar_tac
    split
    · rename_i exceeds
      have bad : ¬ hi.val ≤ ids.val.length := by scalar_tac
      simp [bad]
    · rename_i inside
      have safe : hi.val ≤ ids.val.length := by scalar_tac
      have scan (flag : lo.val = hi.val ∨ PackMatching.Source.declared asserted row.val = true) :
          (do
            let a ← lift (UScalar.cast .Usize lo)
            let b ← lift (UScalar.cast .Usize hi)
            provenance.check_row ids a b docs) ⦃ r =>
            r = .Valid ↔ lo.val ≤ hi.val ∧ hi.val ≤ ids.val.length ∧
              (lo.val = hi.val ∨ PackMatching.Source.declared asserted row.val = true) ∧
              Entries ids lo.val hi.val docs.val lo.val ⦄ := by
        apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .Usize lo (by scalar_tac))
        intro l sameL
        apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .Usize hi (by scalar_tac))
        intro h sameH
        apply Aeneas.Std.WP.spec_mono (check_row_loop_correct ids l h docs l (by simpa [sameH] using safe))
        intro r valid
        simpa [sameL, sameH, normal, safe, flag] using valid
      split
      · rename_i nonempty
        have diff : lo.val ≠ hi.val := by scalar_tac
        have check := PackMatching.Source.asserted_correct asserted row
        apply Aeneas.Std.WP.spec_bind check
        intro b eq
        cases b with
        | true => exact scan (.inr eq.symm)
        | false => simp [diff, ← eq]
      · rename_i empty
        have same : lo.val = hi.val := by scalar_tac
        exact scan (.inl same)

private theorem check_loop_correct (offsets : Slice U64) (ids : Slice U32) (asserted : Slice U8)
    (rows docs row : Usize) (endPos : U64) (endOk : endPos.val = ids.val.length)
    (room : offsets.val.length = rows.val + 1) :
    provenance.check_loop offsets ids rows docs asserted endPos row .Valid ⦃ r =>
      r = .Valid ↔ ∀ i, row.val ≤ i → i < rows.val → Row offsets ids asserted docs.val i ⦄ := by
  rw [provenance.check_loop.eq_def]
  split
  · rename_i more
    have fits : row.val < rows.val := by scalar_tac
    apply Aeneas.Std.WP.spec_bind (check_entry_correct offsets ids asserted row docs endPos endOk (by omega))
    intro result verified
    cases result with
    | Valid =>
      simp only [Aeneas.Std.bind_ok, ite_true]
      step as ⟨next, advance⟩
      apply Aeneas.Std.WP.spec_mono (check_loop_correct offsets ids asserted rows docs next endPos endOk room)
      intro answer remaining
      rw [remaining]
      constructor
      · intro later i start endAt
        by_cases current : i = row.val
        · exact current.symm ▸ verified.mp rfl
        · exact later _ (by omega) endAt
      · exact fun all i h endAt => all i (by omega) endAt
    | Offsets | Range | InferredSources | Document | Order =>
      simp only [Aeneas.Std.bind_ok, Bool.false_eq_true, ite_false, Aeneas.Std.WP.spec_ok]
      exact ⟨(fun h => by cases h), fun all => verified.mpr (all _ (by omega) fits)⟩
  · rename_i done
    rw [Aeneas.Std.WP.spec_ok]
    exact ⟨fun _ _ _ _ => by scalar_tac, fun _ => rfl⟩
termination_by rows.val - row.val
decreasing_by scalar_decr_tac

theorem check_correct (offsets : Slice U64) (ids : Slice U32) (asserted : Slice U8)
    (rows docs : Usize) :
    provenance.check offsets ids rows docs asserted ⦃ r => r = .Valid ↔
      Valid offsets ids asserted docs.val rows.val ⦄ := by
  unfold provenance.check Valid Shape
  dsimp only
  split
  · rename_i none
    have no : offsets.val.length = 0 := by scalar_tac
    simp [no]
  · rename_i some
    have positive : 0 < offsets.val.length := by scalar_tac
    step as ⟨last, sub⟩
    split
    · rename_i wrong
      have bad : offsets.val.length ≠ rows.val + 1 := by scalar_tac
      simp [bad]
    · rename_i size
      have correct : offsets.val.length = rows.val + 1 := by scalar_tac
      simp only [correct, true_and]
      have room64 : (Slice.len ids).val ≤ UScalar.max .U64 := by
        rw [UScalar.max_UScalarTy_U64_eq]
        have current := Slice.length_ineq ids
        have platform : Usize.max ≤ U64.max := by
          rcases Usize.bounds_eq with h | h <;> rw [h]
          · simp [U32.max_eq, U64.max_eq]
        exact current.trans platform
      apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .U64 (Slice.len ids) room64)
      intro endPos casted
      have lastOk : last.val = rows.val := by scalar_tac
      have endOk : endPos.val = ids.val.length := by scalar_tac
      apply Aeneas.Std.WP.spec_bind (offset_read offsets 0#usize (by scalar_tac))
      intro first firstEq
      have zero : (0#usize).val = 0 := by decide
      rw [zero] at firstEq
      rw [← firstEq]
      split
      · rename_i wrong
        have bad : first.val ≠ 0 := by scalar_tac
        simp [bad]
      · rename_i starts
        have startsZero : first.val = 0 := by scalar_tac
        simp only [startsZero, true_and]
        apply Aeneas.Std.WP.spec_bind (offset_read offsets last (by omega))
        intro final finalEq
        rw [lastOk] at finalEq
        rw [← finalEq]
        split
        · rename_i wrongEnd
          have bad : final.val ≠ ids.val.length := by scalar_tac
          simp [bad]
        · rename_i ends
          have sizeOk : final.val = ids.val.length := by scalar_tac
          simpa [zero, sizeOk] using
            check_loop_correct offsets ids asserted rows docs 0#usize endPos endOk correct

/-- info: 'PackProvenance.check_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms check_correct

end PackProvenance
