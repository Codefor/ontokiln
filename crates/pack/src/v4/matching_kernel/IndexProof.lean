import crates.pack.src.v4.matching_kernel.Proof
import Mathlib.Data.List.Perm.Subperm

/-!
Index validation closes the data invariant assumed by the matching proof.
An accepted index is a strictly sorted, in-bounds list of exactly as many
IDs as there are rows. It follows that it is a permutation of all row IDs.
-/

open Aeneas Aeneas.Std Result ontokiln_pack.v4

namespace PackMatching.Source

private def rowKey (s : Quads) (a : Bitmap) (o : Order) (id : U32) : Nat :=
  rowRank o (rowAt s a id.val)

private def OrderedIds (s : Quads) (a : Bitmap) (o : Order) (ids : List U32) : Prop :=
  (∀ id ∈ ids, id.val < s.val.length) ∧ ids.Pairwise (fun i j => rowKey s a o i < rowKey s a o j)

/-- Independent sorted-index contract, with an optional predecessor for a suffix. -/
private def SuffixValid (s : Quads) (a : Bitmap) (o : Order)
    (previous : Option RawQuad) (ids : List U32) : Prop :=
  OrderedIds s a o ids ∧
    ∀ k, previous = some k → ∀ id ∈ ids, rankKey (decodeKey k) < rowKey s a o id

private theorem suffix_cons {s : Quads} {a : Bitmap} {o : Order}
    {previous : Option RawQuad} {first : U32} {rest : List U32} {keyRank : Nat} {key : RawQuad}
    (rankEq : rankKey (decodeKey key) = rowKey s a o first)
    (lower : keyRank = rankKey (decodeKey key)) :
    SuffixValid s a o previous (first :: rest) ↔
      first.val < s.val.length ∧
      (∀ k, previous = some k → rankKey (decodeKey k) < keyRank) ∧
      SuffixValid s a o (some key) rest := by
  subst keyRank
  constructor
  · rintro ⟨⟨inside, sorted⟩, prev⟩
    refine ⟨inside first (by simp), ?_, ⟨⟨?_, sorted.of_cons⟩, ?_⟩⟩
    · intro k hk
      rw [rankEq]
      exact prev k hk first (by simp)
    · intro id h
      exact inside id (by simp [h])
    · intro k hk id hi
      cases hk
      rw [rankEq]
      exact List.rel_of_pairwise_cons sorted hi
  · rintro ⟨inHead, hprev, ⟨⟨inTail, sorted⟩, headTail⟩⟩
    have hh : ∀ id ∈ rest, rowKey s a o first < rowKey s a o id := by
      intro id hi
      rw [← rankEq]
      exact headTail key rfl id hi
    refine ⟨⟨?_, List.pairwise_cons.mpr ⟨hh, sorted⟩⟩, ?_⟩
    · intro id h
      rcases List.mem_cons.mp h with rfl | hi
      · exact inHead
      · exact inTail id hi
    · intro k hk id hi
      have before := hprev k hk
      rw [rankEq] at before
      rcases List.mem_cons.mp hi with rfl | hi
      · exact before
      · exact Nat.lt_trans before (hh id hi)

private theorem increasing_spec (previous : Option RawQuad) (current : RawQuad) :
    matching_kernel.increasing previous current ⦃ b =>
      b = true ↔ ∀ k, previous = some k → rankKey (decodeKey k) < rankKey (decodeKey current) ⦄ := by
  cases previous with
  | none => simp [matching_kernel.increasing]
  | some prev => simp [matching_kernel.increasing, before_correct]

private theorem check_loop (s : Quads) (a : Bitmap) (index : Index) (o : Usize)
    (previous : Option RawQuad) (start : Usize) :
    matching_kernel.check_index_loop s index o previous start ⦃ result =>
      result = .Valid ↔ SuffixValid s a (orderOf o.val) previous (index.val.drop start.val) ⦄ := by
  have maxLen := Slice.length_ineq index
  rw [matching_kernel.check_index_loop.eq_def]
  dsimp only
  split
  · rename_i inIndex
    have hIndex : start.val < index.val.length := by scalar_tac
    have suffix := List.drop_eq_getElem_cons hIndex
    rw [get_slice _ _ hIndex]
    simp only [Aeneas.Std.bind_ok, lift]
    let first := (index.val[start.val] : U32)
    let row := UScalar.cast .Usize first
    split
    · rename_i outOfBounds
      have h : ¬first.val < s.val.length := by
        have h' : s.val.length ≤ row.val := by scalar_tac
        simpa [row] using (Nat.not_lt.mpr h')
      simp only [Aeneas.Std.WP.spec_ok, suffix]
      constructor
      · intro invalid
        cases invalid
      · intro good
        exact (h (good.1.1 first (by exact List.mem_cons_self))).elim
    · rename_i inQuad
      have hRow : row.val < s.val.length := by scalar_tac
      have hFirst : first.val < s.val.length := by simpa [row] using hRow
      rw [get_slice _ _ hRow]
      simp only [Aeneas.Std.bind_ok]
      obtain ⟨current, readKey, keyEq⟩ := key_correct s.val[row.val] o
      rw [readKey]
      simp only [Aeneas.Std.bind_ok]
      have rankEq : rankKey (decodeKey current) = rowKey s a (orderOf o.val) first := by
        simp [rowKey, rowRank, keyEq, PackMatching.key, row, rowAt,
          List.getElem?_eq_getElem hFirst]
      rw [suffix, suffix_cons rankEq rfl]
      apply Aeneas.Std.WP.spec_bind (increasing_spec previous current)
      intro accepted he
      cases ha : accepted
      · have rejected : ¬∀ k, previous = some k →
            rankKey (decodeKey k) < rankKey (decodeKey current) := fun yes => Bool.false_ne_true (ha.symm.trans (he.mpr yes))
        simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.WP.spec_ok]
        constructor
        · intro invalid
          cases invalid
        · intro good
          exact (rejected good.2.1).elim
      · have precedes : ∀ k, previous = some k →
            rankKey (decodeKey k) < rankKey (decodeKey current) := he.mp ha
        simp only [↓reduceIte]
        step as ⟨next, hnext⟩
        have later := check_loop s a index o (some current) next
        apply Aeneas.Std.WP.spec_mono later
        intro result good
        rw [hnext] at good
        exact good.trans (and_iff_right precedes).symm |>.trans (and_iff_right hFirst).symm
  · rename_i done
    have empty : index.val.drop start.val = [] :=
      List.drop_of_length_le (by scalar_tac)
    simp [empty, SuffixValid, OrderedIds]
termination_by index.val.length - start.val
decreasing_by scalar_decr_tac

private theorem check_index_spec (s : Quads) (a : Bitmap) (index : Index) (o : Usize) :
    matching_kernel.check_index s index o ⦃ result =>
      result = .Valid ↔ index.val.length = s.val.length ∧ OrderedIds s a (orderOf o.val) index.val ⦄ := by
  unfold matching_kernel.check_index
  dsimp only
  split
  · rename_i neq
    have ne : index.val.length ≠ s.val.length := by simpa [UScalar.eq_equiv] using neq
    simp [ne]
  · rename_i eq
    have same : index.val.length = s.val.length := by
      simpa [bne, UScalar.eq_equiv] using eq
    have good := check_loop s a index o none 0#usize
    simpa [same, SuffixValid] using good

private theorem wellFormedIndex (s : Storage) (order : Order)
    (n : (s.index order).val.length = s.quads.val.length)
    (h : OrderedIds s.quads s.bitmap order (s.index order).val) :
    InBounds s.quads (s.index order) ∧
    (s.model.index order).Perm s.model.physical ∧
      (s.model.index order).Pairwise (fun a b => rowRank order a ≤ rowRank order b) := by
  let ids := (s.index order).val.map UScalar.val
  have distinct : ids.Nodup := by
    rw [List.Nodup, List.pairwise_map]
    apply h.2.imp
    intro i j lt same
    have hh : rowKey s.quads s.bitmap order i = rowKey s.quads s.bitmap order j := by
      simp [rowKey, same]
    omega
  have contained : ids ⊆ List.range s.quads.val.length := by
    intro id present
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp present
    exact List.mem_range.mpr (h.1 i hi)
  obtain ⟨l, pp, sub⟩ := distinct.subperm contained
  have eq : l = List.range s.quads.val.length := sub.eq_of_length (by simpa [ids] using pp.length_eq.trans (show ids.length = s.quads.val.length by simpa [ids] using n))
  subst l
  refine ⟨h.1, ?_, ?_⟩
  · simpa [ids, Storage.model, resolved, List.map_map, Function.comp_def] using
      pp.symm.map (rowAt s.quads s.bitmap)
  · change (resolved s.quads s.bitmap (s.index order)).Pairwise _
    rw [resolved, List.pairwise_map]
    exact h.2.imp (fun h => Nat.le_of_lt h)

theorem index_integrity_establishes_validity (p : ontokiln_pack.v4.PackV4) :
    ontokiln_pack.v4.matching.PackV4.index_integrity p ⦃ result =>
      result = .Valid → (Storage.ofPack p).Valid ⦄ := by
  let s := Storage.ofPack p
  have check (o : Order) := check_index_spec s.quads s.bitmap (s.index o) (orderCode o)
  unfold ontokiln_pack.v4.matching.PackV4.index_integrity
  apply Aeneas.Std.WP.spec_bind (check .spo)
  intro spo hspo
  cases spo <;> simp
  apply Aeneas.Std.WP.spec_bind (check .pos)
  intro pos hpos
  cases pos <;> simp
  apply Aeneas.Std.WP.spec_mono (check .osp)
  intro osp hosp accepted
  have ok (o : Order) : InBounds s.quads (s.index o) ∧
      (s.model.index o).Perm s.model.physical ∧
        (s.model.index o).Pairwise (fun a b => rowRank o a ≤ rowRank o b) := by
    have raw : (s.index o).val.length = s.quads.val.length ∧
        OrderedIds s.quads s.bitmap o (s.index o).val := by
      cases o
      · exact hspo.mp rfl
      · exact hpos.mp rfl
      · exact hosp.mp accepted
    exact wellFormedIndex s o raw.1 raw.2
  refine ⟨⟨?_, fun o => (ok o).2⟩, fun o => (ok o).1⟩
  simpa [Storage.model, rowAt, List.map_map, Function.comp_def] using
    (List.nodup_range : (List.range s.quads.val.length).Nodup)

/-- Physical rows must occur in each index exactly once, in strict key
order. Bounds, strictness and equal lengths imply the permutation. -/
def IndexReady (s : Storage) (o : Order) : Prop :=
  (s.index o).val.length = s.quads.val.length ∧
    OrderedIds s.quads s.bitmap o (s.index o).val

private theorem accepted_iff {r : Result matching_kernel.IndexCheck} {P : Prop}
    (h : r ⦃ x => x = .Valid ↔ P ⦄) : r = .ok .Valid ↔ P := by
  cases r <;> simp_all

/-- Completeness matters: rejecting every layout would make refinement
after successful acceptance vacuous. This checks only the index gate. -/
theorem index_integrity_exact (p : ontokiln_pack.v4.PackV4) :
    ontokiln_pack.v4.matching.PackV4.index_integrity p = .ok .Valid ↔
      ∀ o, IndexReady (Storage.ofPack p) o := by
  let s := Storage.ofPack p
  have check (o : Order) :
      matching_kernel.check_index s.quads (s.index o) (orderCode o) ⦃ r =>
        r = .Valid ↔ IndexReady s o ⦄ := by
    simpa only [IndexReady, orderRoundTrip] using
      check_index_spec s.quads s.bitmap (s.index o) (orderCode o)
  have all : (∀ o, IndexReady s o) ↔
      IndexReady s .spo ∧ IndexReady s .pos ∧ IndexReady s .osp :=
    ⟨fun h => ⟨h _, h _, h _⟩, fun h o => by cases o <;> simp [h]⟩
  rw [all]
  apply accepted_iff
  unfold ontokiln_pack.v4.matching.PackV4.index_integrity
  apply Aeneas.Std.WP.spec_bind (check .spo)
  intro spo hs
  cases spo <;> simp [← hs]
  apply Aeneas.Std.WP.spec_bind (check .pos)
  intro pos hp
  cases pos <;> simp [← hp]
  exact check .osp

/-- For every quad there is a nonempty accepted index layout. This is
not a claim about metadata, dictionary or provenance validation. -/
theorem singleton_accepted (q : RawQuad) :
    ∃ p : ontokiln_pack.v4.PackV4, p.quads.val = [q] ∧
      ontokiln_pack.v4.matching.PackV4.index_integrity p = .ok .Valid := by
  let idx := alloc.vec.Vec.from [0#u32] (by simp; scalar_tac)
  let p : ontokiln_pack.v4.PackV4 :=
    ⟨.new _, .from [q] (by simp; scalar_tac), .new _, idx, idx, idx, .new _, .new _,
      ⟨"", "", true, "", "", .new _⟩⟩
  refine ⟨p, rfl, (index_integrity_exact p).mpr ?_⟩
  intro o
  have one : ((Storage.ofPack p).index o).val = [0#u32] := by cases o <;> rfl
  have rows : (Storage.ofPack p).quads.val = [q] := rfl
  simp [IndexReady, OrderedIds, one, rows]

theorem matching_after_acceptance
    (p : ontokiln_pack.v4.PackV4) (q : matching_kernel.Query)
    (accepted : ontokiln_pack.v4.matching.PackV4.index_integrity p = .ok .Valid) :
    runPack p q ⦃ rows =>
      rows.Perm ((fullScan (decodeQuery q) (Storage.ofPack p).model).map observe) ⦄ := by
  have checked := index_integrity_establishes_validity p
  rw [accepted, Aeneas.Std.WP.spec_ok] at checked
  exact pack_v4_matching_refines_scan p q (checked rfl)

/-- info: 'PackMatching.Source.matching_after_acceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms matching_after_acceptance

end PackMatching.Source
