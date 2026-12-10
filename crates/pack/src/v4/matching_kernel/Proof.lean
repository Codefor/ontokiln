import FullPack
import crates.pack.src.v4.matching

/-!
Refinement proof for the Aeneas translation of the production search kernel.
The specification is the independent scan and iterator model in matching.lean.
-/

open Aeneas Aeneas.Std Result ontokiln_pack.v4
open scoped Aeneas

namespace PackMatching.Source

abbrev RawQuad := Aeneas.Std.Array U32 4#usize
abbrev Quads := Slice RawQuad
abbrev Index := Slice U32
abbrev Bitmap := Slice U8

def word (v : U32) : PackMatching.Word := ⟨v.val, by scalar_tac⟩

def digit (q : RawQuad) (i : Nat) : U32 := q.val[i]?.getD 0#u32

def decodeQuad (q : RawQuad) : PackMatching.Quad :=
  ⟨word (digit q 0), word (digit q 1), word (digit q 2), word (digit q 3)⟩

def decodeKey (q : RawQuad) : PackMatching.Key :=
  ⟨word (digit q 0), word (digit q 1), word (digit q 2), word (digit q 3)⟩

def unword (w : PackMatching.Word) : U32 := U32.ofNatCore w.val w.isLt

@[simp] theorem unword_val (w : PackMatching.Word) : (unword w).val = w.val :=
  U32.ofNatCore_val_eq w.isLt

def encodeKey (k : PackMatching.Key) : RawQuad :=
  .make 4#usize [unword k.a, unword k.b, unword k.c, unword k.g]

def orderOf (i : Nat) : PackMatching.Order :=
  match i with
  | 1 => .pos
  | 2 => .osp
  | _ => .spo

def decodeView : matching_kernel.View → PackMatching.View
  | .Asserted => .asserted
  | .Inferred => .inferred
  | .Closure => .closure

def decodeQuery (q : matching_kernel.Query) : PackMatching.Query :=
  ⟨q.subject.map word, q.predicate.map word, q.object.map word,
   q.graph.map word, decodeView q.view⟩

/-- Abstract observation of the same bytes as Pack's assertion bitmap.
    Missing bitmap bytes are unasserted, as in the Rust API. -/
def declared (a : Bitmap) (i : Nat) : Bool :=
  let byte := a.val[i / 8]?.getD 0#u8
  byte.bv.getLsbD (i % 8)

def rowAt (quads : Quads) (a : Bitmap) (id : Nat) : PackMatching.Row :=
  ⟨id, decodeQuad (quads.val[id]?.getD default), declared a id⟩

def resolved (quads : Quads) (a : Bitmap) (index : Index) : List PackMatching.Row :=
  index.val.map (fun id => rowAt quads a id.val)

/-- Direct bounds hypothesis for reading one index's row IDs. -/
def InBounds (quads : Quads) (index : Index) : Prop :=
  ∀ row ∈ index.val, row.val < quads.val.length

@[simp] private theorem get_digit (q : RawQuad) (i : Usize) (h : i.val < 4) :
    Aeneas.Std.Array.index_usize q i = .ok (digit q i.val) := by
  have hi : i.val < q.val.length := by simpa using h
  simp [Aeneas.Std.Array.index_usize, digit, List.getElem?_eq_getElem hi]

private theorem decode_encoded_key (k : PackMatching.Key) :
    decodeKey (encodeKey k) = k := by
  cases k
  simp [decodeKey, encodeKey, digit, word]

private theorem chooseIndex (q : matching_kernel.Query) :
    ∃ i, matching_kernel.index_selection.select_index q.subject.isSome
      q.predicate.isSome q.object.isSome = .ok i ∧
      orderOf i.val = PackMatching.selectOrder (decodeQuery q) := by
  rcases q with ⟨s,p,o,g,view⟩
  cases s <;> cases p <;> cases o <;>
    simp [matching_kernel.index_selection.select_index, orderOf, PackMatching.selectOrder, decodeQuery]

private theorem key_correct (q : RawQuad) (o : Usize) :
    ∃ k, matching_kernel.key q o = .ok k ∧
      decodeKey k = PackMatching.key (orderOf o.val) ⟨0, decodeQuad q, false⟩ := by
  unfold matching_kernel.key
  split <;> rename_i eq
  all_goals simp_all [get_digit, orderOf, decodeQuad, decodeKey, PackMatching.key, digit]

private theorem compare_congr {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p
  · simp [hp, h.mp hp]
  · have hq : ¬q := fun yes => hp (h.mpr yes)
    simp [hp, hq]

private theorem before_correct (a b : RawQuad) (inclusive : Bool) :
    matching_kernel.before a b inclusive =
      .ok (if inclusive
        then decide (rankKey (decodeKey a) ≤ rankKey (decodeKey b))
        else decide (rankKey (decodeKey a) < rankKey (decodeKey b))) := by
  have h1 := (word (digit a 1)).isLt
  have h2 := (word (digit a 2)).isLt
  have h3 := (word (digit a 3)).isLt
  have h4 := (word (digit b 1)).isLt
  have h5 := (word (digit b 2)).isLt
  have h6 := (word (digit b 3)).isLt
  simp only [word] at h1 h2 h3 h4 h5 h6
  cases inclusive <;>
    simp [matching_kernel.before, get_digit, matching_kernel.matching_bounds.upper_keeps,
      decodeKey, rankKey, PackKeyOrder.rank, Nat.add_mul, word, UScalar.eq_equiv]
  all_goals
    split_ifs <;> congr 1 <;> (apply compare_congr; omega)

@[simp] private theorem permits_correct (want : Option U32) (actual : U32) :
    matching_kernel.allows want actual = .ok (permits (want.map word) (word actual)) := by
  cases want with
  | none => rfl
  | some x =>
    change .ok (decide (x = actual)) = Result.ok (word x == word actual)
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [UScalar.eq_equiv, beq_iff_eq, Fin.ext_iff, word]

private theorem get_slice {α : Type} (s : Slice α) (i : Usize)
    (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok s.val[i.val] := by
  simp [Slice.index_usize, List.getElem?_eq_getElem h]

@[simp] private theorem cast_row (i : U32) :
    (UScalar.cast .Usize i).val = i.val := by
  have h : i.val ≤ UScalar.max .Usize := by scalar_tac
  have spec := UScalar.cast_inBounds_spec .Usize i h
  simp only [lift, Aeneas.Std.WP.spec_ok] at spec
  exact spec

private def boundPred (o : Usize) (bound : RawQuad) (inclusive : Bool)
    (row : PackMatching.Row) : Bool :=
  if inclusive
  then decide (rowRank (orderOf o.val) row ≤ rankKey (decodeKey bound))
  else decide (rowRank (orderOf o.val) row < rankKey (decodeKey bound))

private theorem probe (quads : Quads) (a : Bitmap) (index : Index) (valid : InBounds quads index)
    (bound : RawQuad) (o : Usize) (inclusive : Bool) (i : Usize)
    (hi : i.val < index.val.length) :
    matching_kernel.probe quads index i bound o inclusive =
      .ok (boundPred o bound inclusive
        (getElem (resolved quads a index) i.val (by simpa [resolved] using hi))) := by
  have hid := valid index.val[i.val] (List.getElem_mem hi)
  obtain ⟨k, hk, dek⟩ := key_correct quads.val[index.val[i.val].val] o
  unfold matching_kernel.probe
  rw [get_slice _ _ hi]
  simp only [Aeneas.Std.bind_ok, lift]
  rw [get_slice _ _ (by simpa using hid)]
  simp only [Aeneas.Std.bind_ok, cast_row]
  rw [hk]
  simp [before_correct, dek, resolved, rowAt, List.getElem?_eq_getElem hid, boundPred, rowRank,
    PackMatching.key]

/-- Every actual binary-search iteration preserves an enclosing interval and
    strictly reduces its length. At exit the candidate cut is base or base+1. -/
private theorem binaryLoop (quads : Quads) (a : Bitmap) (index : Index)
    (valid : InBounds quads index) (bound : RawQuad) (o : Usize) (inclusive : Bool)
    (cut : Nat)
    (partitioned : ∀ i (hi : i < index.val.length),
      boundPred o bound inclusive (getElem (resolved quads a index) i (by simpa [resolved] using hi)) =
        decide (i < cut))
    (size base : Usize) (positive : 0 < size.val)
    (within : base.val + size.val ≤ index.val.length)
    (lower : base.val ≤ cut) (upper : cut ≤ base.val + size.val) :
    matching_kernel.partition_loop quads index bound o inclusive size base
      ⦃ stop => stop.val ≤ cut ∧ cut ≤ stop.val + 1 ∧ stop.val < index.val.length ⦄ := by
  have maxLen := Slice.length_ineq index
  rw [matching_kernel.partition_loop.eq_def]
  split
  · rename_i larger
    step as ⟨half, hhalf⟩
    have halfPositive : 0 < half.val := by
      simp at hhalf larger
      omega
    step as ⟨mid, hmid⟩
    have midValid : mid.val < index.val.length := by scalar_tac
    -- Group the reads and key comparison so their storage refinement is reused.
    have tested := probe quads a index valid bound o inclusive mid midValid
    rw [partitioned mid.val midValid] at tested
    rw [tested]
    simp only [Aeneas.Std.bind_ok]
    by_cases h : mid.val < cut
    · simp only [h, decide_true, ↓reduceIte, Aeneas.Std.bind_ok]
      step as ⟨size', hsize'⟩
      exact binaryLoop quads a index valid bound o inclusive cut partitioned
        size' mid (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte, Aeneas.Std.bind_ok]
      step as ⟨size', hsize'⟩
      exact binaryLoop quads a index valid bound o inclusive cut partitioned
        size' base (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
  · simp
    scalar_tac
termination_by size.val
decreasing_by all_goals omega

private theorem partition_cut (quads : Quads) (a : Bitmap) (index : Index)
    (valid : InBounds quads index) (bound : RawQuad) (o : Usize) (inclusive : Bool)
    (cut : Nat) (cutValid : cut ≤ index.val.length)
    (partitioned : ∀ i (hi : i < index.val.length),
      boundPred o bound inclusive (getElem (resolved quads a index) i (by simpa [resolved] using hi)) =
        decide (i < cut)) :
    matching_kernel.partition quads index bound o inclusive ⦃ i => i.val = cut ⦄ := by
  have maxLen := Slice.length_ineq index
  unfold matching_kernel.partition
  dsimp only
  split
  · rename_i empty
    have h : index.val.length = 0 := by simpa [UScalar.eq_equiv] using empty
    simp
    omega
  · rename_i nonempty
    have h : index.val.length ≠ 0 := by simpa [UScalar.eq_equiv] using nonempty
    have run := binaryLoop quads a index valid bound o inclusive cut partitioned
      (Slice.len index) 0#usize (by simp; omega) (by simp) (by simp) (by simpa)
    apply Aeneas.Std.WP.spec_bind run
    intro base hbase
    obtain ⟨lower, upper, atBase⟩ := hbase
    have tested := probe quads a index valid bound o inclusive base atBase
    rw [partitioned base.val atBase] at tested
    rw [tested]
    simp only [Aeneas.Std.bind_ok]
    by_cases exactBase : base.val < cut
    · simp only [exactBase, decide_true, ↓reduceIte]
      step
      scalar_tac
    · simp [exactBase]
      omega

private theorem mask_bit (b : BitVec 8) (n : Nat) (h : n < 8) :
    decide (b &&& ((1 : BitVec 8) <<< n) ≠ 0) = b.getLsbD n := by
  change decide (b &&& BitVec.twoPow 8 n ≠ 0) = b.getLsbD n
  rw [BitVec.and_twoPow]
  cases hb : b.getLsbD n
  · simp
  · have nz : BitVec.twoPow 8 n ≠ 0 := by
      intro eq
      have atBit : (BitVec.twoPow 8 n).getLsbD n = true := by
        rw [BitVec.getLsbD_twoPow]
        simp [h]
      rw [eq] at atBit
      simp at atBit
    simpa only [↓reduceIte, hb, decide_eq_true_eq] using nz


private theorem asserted_correct (asserted : Bitmap) (id : Usize) :
    matching_kernel.is_asserted asserted id ⦃ b => b = declared asserted id.val ⦄ := by
  unfold matching_kernel.is_asserted
  step as ⟨byte, hbyte⟩
  split
  · rename_i within
    step as ⟨v, hv⟩
    step as ⟨offset, hoffset⟩
    step as ⟨mask, hmask⟩
    rename_i hmaskBits
    have bound : id.val / 8 < asserted.val.length := by scalar_tac
    have valEq : v = asserted.val[id.val / 8] := by simpa [hbyte] using hv
    have maskEq : mask.bv = (1 : BitVec 8) <<< (id.val % 8) := by
      simpa [hoffset] using hmaskBits
    have maskTest : (v &&& mask != 0#u8) =
        decide (v.bv &&& mask.bv ≠ (0 : BitVec 8)) := by
      apply Bool.eq_iff_iff.mpr
      simp [bne, UScalar.eq_equiv_bv_eq]
    simp only [lift, Aeneas.Std.bind_ok, Aeneas.Std.WP.spec_ok]
    rw [maskTest, maskEq, mask_bit _ _ (Nat.mod_lt _ (by decide))]
    simp [declared, List.getElem?_eq_getElem bound, valEq]
  · rename_i outside
    have h : asserted.val.length ≤ id.val / 8 := by scalar_tac
    simp [declared, List.getElem?_eq_none h]

private theorem visible_correct (asserted : Bitmap) (id : Usize) (view : matching_kernel.View) :
    matching_kernel.visible asserted id view
      ⦃ b => b = visible (decodeView view) (declared asserted id.val) ⦄ := by
  cases view
  · exact asserted_correct asserted id
  · unfold matching_kernel.visible
    apply Aeneas.Std.WP.spec_bind (asserted_correct asserted id)
    intro x hx
    simp [hx, decodeView, visible]
  · simp [matching_kernel.visible, decodeView, visible]

private theorem eligible_correct (q : matching_kernel.Query) (quad : RawQuad)
    (a : Bitmap) (id : Usize) :
    matching_kernel.eligible q quad a id
      ⦃ b => b = matchesRow (decodeQuery q) ⟨id.val, decodeQuad quad, declared a id.val⟩ ⦄ := by
  have g0 := get_digit quad 0#usize (by simp)
  have g1 := get_digit quad 1#usize (by simp)
  have g2 := get_digit quad 2#usize (by simp)
  have g3 := get_digit quad 3#usize (by simp)
  simp only [matching_kernel.eligible, g0, g1, g2, g3, Aeneas.Std.bind_ok,
    permits_correct, matchesRow, decodeQuery, decodeQuad]
  have z0 : (0#usize).val = 0 := by simp
  have z1 : (1#usize).val = 1 := by simp
  have z2 : (2#usize).val = 2 := by simp
  have z3 : (3#usize).val = 3 := by simp
  simp only [z0, z1, z2, z3]
  cases hs : permits (q.subject.map word) (word (digit quad 1))
  · simp
  · simp only [↓reduceIte, Bool.true_and]
    cases hp : permits (q.predicate.map word) (word (digit quad 2))
    · simp
    · simp only [↓reduceIte, Bool.true_and]
      cases ho : permits (q.object.map word) (word (digit quad 3))
      · simp
      · simp only [↓reduceIte, Bool.true_and]
        cases hg : permits (q.graph.map word) (word (digit quad 0))
        · simp
        · simpa only [hg, ↓reduceIte, Bool.true_and] using visible_correct a id q.view

def window (quads : Quads) (a : Bitmap) (index : Index) (low high : Nat) :
    List PackMatching.Row :=
  ((resolved quads a index).drop low).take (high - low)

private theorem window_cons (quads : Quads) (a : Bitmap) (index : Index)
    (low high : Nat) (h : low < high) (within : high ≤ index.val.length) :
    window quads a index low high =
      rowAt quads a (getElem index.val low (by omega)).val ::
        window quads a index (low + 1) high := by
  unfold window
  rw [List.drop_eq_getElem_cons (by simp [resolved]; omega)]
  rw [show high - low = (high - (low + 1)).succ by omega]
  simp [resolved]

abbrev Item := Usize × RawQuad

def decodeItem (item : Item) : Nat × PackMatching.Quad :=
  (item.1.val, decodeQuad item.2)

def observe (row : PackMatching.Row) : Nat × PackMatching.Quad :=
  (row.id, row.quad)

private def stepObservation (query : matching_kernel.Query) (rows : List PackMatching.Row) :
    Option (Nat × PackMatching.Quad) × List PackMatching.Row :=
  match PackMatching.step (matchesRow (decodeQuery query)) rows with
  | none => (none, [])
  | some (head, rest) => (some (observe head), rest)

/-- One call consumes precisely the rejected prefix and the first eligible
    row; the returned state preserves the untouched suffix. -/
private theorem cursorLoop (quads : Quads) (index : Index) (a : Bitmap)
    (valid : InBounds quads index) (cursor limit : Usize) (within : limit.val ≤ index.val.length)
    (query : matching_kernel.Query) :
    matching_kernel.Matches.Insts.CoreIterTraitsIteratorIteratorPairUsizeArrayU324.next_loop
        quads index a cursor limit query ⦃ out =>
      (out.1.map decodeItem, window quads a index out.2.val limit.val) =
        stepObservation query (window quads a index cursor.val limit.val) ⦄ := by
  have maxLen := Slice.length_ineq index
  rw [matching_kernel.Matches.Insts.CoreIterTraitsIteratorIteratorPairUsizeArrayU324.next_loop.eq_def]
  split
  · rename_i more
    have cursorInside : cursor.val < index.val.length := by scalar_tac
    have unpack := window_cons quads a index cursor.val limit.val (by scalar_tac) within
    rw [get_slice _ _ cursorInside]
    simp only [Aeneas.Std.bind_ok, lift]
    let id := UScalar.cast .Usize index.val[cursor.val]
    have hid : id.val < quads.val.length := by
      simpa [id] using valid index.val[cursor.val] (List.getElem_mem cursorInside)
    step as ⟨next, hnext⟩
    rw [get_slice _ _ hid]
    simp only [Aeneas.Std.bind_ok]
    apply Aeneas.Std.WP.spec_bind (eligible_correct query quads.val[id.val] a id)
    intro accepted ha
    have headEq : rowAt quads a index.val[cursor.val].val =
        ⟨id.val, decodeQuad quads.val[id.val], declared a id.val⟩ := by
      have castEq : id.val = index.val[cursor.val].val := by simp [id]
      simp [rowAt, ← castEq, List.getElem?_eq_getElem hid]
    rw [unpack, headEq]
    cases h : accepted
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have tailSpec := cursorLoop quads index a valid next limit within query
      simpa [stepObservation, PackMatching.step, ← ha, h, hnext] using tailSpec
    · simp only [h, ↓reduceIte, stepObservation, PackMatching.step, ← ha, Aeneas.Std.WP.spec_ok]
      simp [decodeItem, observe, hnext, id]
  · rename_i done
    have h : limit.val - cursor.val = 0 := by scalar_tac
    simp [window, h, stepObservation, PackMatching.step]
termination_by limit.val - cursor.val
decreasing_by scalar_decr_tac

structure Storage where
  quads : Quads
  bitmap : Bitmap
  spo : Index
  pos : Index
  osp : Index

def Storage.index (s : Storage) : Order → Index
  | .spo => s.spo
  | .pos => s.pos
  | .osp => s.osp

def Storage.model (s : Storage) : PackMatching.Pack where
  physical := (List.range s.quads.val.length).map (rowAt s.quads s.bitmap)
  index := fun o => resolved s.quads s.bitmap (s.index o)

/-- Raw reads must be in range and indexes must be sorted permutations of
    physical rows. These are input requirements, not claims about decoding. -/
def Storage.Valid (s : Storage) : Prop :=
  s.model.Valid ∧ ∀ o, InBounds s.quads (s.index o)

def orderCode : Order → Usize
  | .spo => 0#usize
  | .pos => 1#usize
  | .osp => 2#usize

@[simp] theorem orderRoundTrip (o : Order) : orderOf (orderCode o).val = o := by
  cases o <;> rfl

theorem select_eq (q : matching_kernel.Query) :
    matching_kernel.index_selection.select_index q.subject.isSome
      q.predicate.isSome q.object.isSome = .ok (orderCode (selectOrder (decodeQuery q))) := by
  rcases q with ⟨s,p,o,g,view⟩
  cases s <;> cases p <;> cases o <;>
    simp [matching_kernel.index_selection.select_index, selectOrder, decodeQuery, orderCode]

private theorem boundDown (o : Usize) (bound : RawQuad) (inclusive : Bool) (x y : Row)
    (order : rowRank (orderOf o.val) x ≤ rowRank (orderOf o.val) y)
    (inside : boundPred o bound inclusive y = true) :
    boundPred o bound inclusive x = true := by
  cases inclusive <;> simp [boundPred] at inside ⊢ <;> omega

private theorem partition_equals_model (quads : Quads) (bitmap : Bitmap) (index : Index)
    (valid : InBounds quads index) (bound : RawQuad) (o : Usize) (inclusive : Bool)
    (sorted : (resolved quads bitmap index).Pairwise
      (fun a b => rowRank (orderOf o.val) a ≤ rowRank (orderOf o.val) b)) :
    matching_kernel.partition quads index bound o inclusive ⦃ stop =>
      stop.val = partitionPoint (resolved quads bitmap index) (boundPred o bound inclusive) ⦄ := by
  have down := boundDown o bound inclusive
  rw [partitionPoint_correct down sorted]
  apply partition_cut quads bitmap index valid
  · simpa [resolved] using (List.takeWhile_sublist (l := resolved quads bitmap index)
      (boundPred o bound inclusive)).length_le
  · intro i hi
    exact keeps_iff_before down sorted i (by simpa [resolved] using hi)

@[simp] private theorem binding_eq (a : Option U32) (d : U32) :
    matching_kernel.binding a d = .ok (a.getD d) := by
  cases a <;> rfl

private def lowRaw (a b c : Option U32) : RawQuad :=
  .make 4#usize [a.getD 0#u32, b.getD 0#u32, c.getD 0#u32, 0#u32]

private def highRaw (a b c : Option U32) : RawQuad :=
  .make 4#usize [a.getD 4294967295#u32, b.getD 4294967295#u32,
    c.getD 4294967295#u32, 4294967295#u32]

private theorem word_getD (a : Option U32) (d : U32) :
    word (a.getD d) = (a.map word).getD (word d) := by
  cases a <;> rfl

@[simp] private theorem word_zero : word 0#u32 = 0 := rfl
@[simp] private theorem word_max : word 4294967295#u32 = maxWord := rfl

private theorem lowRaw_ok (o : Order) (q : Query) (a b c : Option U32)
    (selected : bounds o q = (a.map word, b.map word, c.map word)) :
    decodeKey (lowRaw a b c) = lowKey o q := by
  simp [lowRaw, decodeKey, digit, lowKey, selected, word_getD]

private theorem highRaw_ok (o : Order) (q : Query) (a b c : Option U32)
    (selected : bounds o q = (a.map word, b.map word, c.map word)) :
    decodeKey (highRaw a b c) = highKey o q := by
  simp [highRaw, decodeKey, digit, highKey, selected, word_getD]

def remaining (m : matching_kernel.Matches) : List Row :=
  window m.quads m.asserted m.permutation m.cursor.val m.end.val

def next (m : matching_kernel.Matches) : Result ((Option Item) × matching_kernel.Matches) :=
  matching_kernel.Matches.Insts.CoreIterTraitsIteratorIteratorPairUsizeArrayU324.next m

theorem next_correct (m : matching_kernel.Matches)
    (valid : InBounds m.quads m.permutation) (within : m.end.val ≤ m.permutation.val.length) :
    next m ⦃ out =>
      out.2.quads = m.quads ∧ out.2.asserted = m.asserted ∧
      out.2.permutation = m.permutation ∧ out.2.end = m.end ∧ out.2.query = m.query ∧
      (out.1.map decodeItem, remaining out.2) = stepObservation m.query (remaining m) ⦄ := by
  unfold next matching_kernel.Matches.Insts.CoreIterTraitsIteratorIteratorPairUsizeArrayU324.next
  apply Aeneas.Std.WP.spec_bind (cursorLoop m.quads m.permutation m.asserted
    valid m.cursor m.end within m.query)
  rintro ⟨out, i⟩ h
  simpa [remaining] using h

def drain : Nat → matching_kernel.Matches → Result (List (Nat × PackMatching.Quad))
  | 0, _ => .fail .assertionFailure
  | fuel + 1, state => do
    let (item, after) ← next state
    match item with
    | none => .ok []
    | some item => do
        let tail ← drain fuel after
        .ok (decodeItem item :: tail)

theorem drain_correct (fuel : Nat) (m : matching_kernel.Matches)
    (valid : InBounds m.quads m.permutation) (within : m.end.val ≤ m.permutation.val.length)
    (enough : (remaining m).length < fuel) :
    drain fuel m ⦃ result =>
      result = (collect (matchesRow (decodeQuery m.query)) fuel (remaining m)).map observe ⦄ := by
  induction fuel generalizing m with
  | zero => omega
  | succ fuel ih =>
    unfold drain
    apply Aeneas.Std.WP.spec_bind (next_correct m valid within)
    rintro ⟨out, after⟩ ⟨hquads, ha, hindex, hlimit, hquery, observed⟩
    dsimp only at hquads ha hindex hlimit hquery observed
    have stepFacts := step_spec (matchesRow (decodeQuery m.query)) (remaining m)
    cases h : PackMatching.step (matchesRow (decodeQuery m.query)) (remaining m) with
    | none =>
      have noItem : out = none := by
        cases out <;> simp_all [stepObservation]
      simp [noItem, collect, h]
    | some p =>
      rcases p with ⟨row, rest⟩
      have small : rest.length < (remaining m).length := by
        rw [h] at stepFacts
        exact stepFacts.1
      cases out with
      | none => simp [stepObservation, h] at observed
      | some item =>
        have ⟨itemEq, restEq⟩ : decodeItem item = observe row ∧ remaining after = rest := by
          simpa [stepObservation, h] using observed
        have enoughAfter : (remaining after).length < fuel := by
          rw [restEq]; omega
        apply Aeneas.Std.WP.spec_bind (ih after (by simpa [hquads, hindex] using valid)
          (by simpa [hlimit, hindex] using within) enoughAfter)
        intro tail ht
        simp [ht, itemEq, restEq, hquery, collect, h]

private def startOf (rows : List Row) (o : Usize) (a b c : Option U32) : Nat :=
  partitionPoint rows (boundPred o (lowRaw a b c) false)

private def endOf (rows : List Row) (o : Usize) (a b c : Option U32) : Nat :=
  partitionPoint rows (boundPred o (highRaw a b c) true)

private theorem range_source (quads : Quads) (bitmap : Bitmap) (index : Index)
    (o : Usize) (a b c : Option U32) (valid : InBounds quads index)
    (sorted : (resolved quads bitmap index).Pairwise
      (fun a b => rowRank (orderOf o.val) a ≤ rowRank (orderOf o.val) b)) :
    matching_kernel.range quads index o a b c ⦃ p =>
      p.2.val ≤ index.val.length ∧
      window quads bitmap index p.1.val p.2.val =
        (if a.isNone then resolved quads bitmap index else
          window quads bitmap index
            (startOf (resolved quads bitmap index) o a b c)
            (endOf (resolved quads bitmap index) o a b c)) ⦄ := by
  cases a with
  | none => simp [matching_kernel.range, core.option.Option.is_none, window, resolved]
  | some a =>
    simp only [matching_kernel.range, core.option.Option.is_none, Option.isNone,
      Bool.false_eq_true, ↓reduceIte, binding_eq, Aeneas.Std.bind_ok]
    let post : (Usize × Usize) → Prop := fun p =>
      p.2.val ≤ index.val.length ∧
      window quads bitmap index p.1.val p.2.val =
        window quads bitmap index
          (startOf (resolved quads bitmap index) o (some a) b c)
          (endOf (resolved quads bitmap index) o (some a) b c)
    change _ ⦃ post ⦄
    apply Aeneas.Std.WP.spec_bind (Pₖ := post) (k := fun start => do
      let stop ← matching_kernel.partition quads index (highRaw (some a) b c) o true
      .ok (start, stop)) (partition_equals_model quads bitmap index
        valid (lowRaw (some a) b c) o false sorted)
    intro start hstart
    apply Aeneas.Std.WP.spec_bind (Pₖ := post) (k := fun stop => .ok (start, stop))
      (partition_equals_model quads bitmap index valid (highRaw (some a) b c) o true sorted)
    intro stop hstop
    apply (Aeneas.Std.WP.spec_ok _).mpr
    constructor
    · rw [hstop, partitionPoint_correct (boundDown o (highRaw (some a) b c) true) sorted]
      simpa [resolved] using (List.takeWhile_sublist (l := resolved quads bitmap index)
        (boundPred o (highRaw (some a) b c) true)).length_le
    · simp [hstart, hstop, startOf, endOf]

private def rawBounds (q : matching_kernel.Query) : Order → Option U32 × Option U32 × Option U32
  | .spo => (q.subject, q.predicate, q.object)
  | .pos => (q.predicate, q.object, q.subject)
  | .osp => (q.object, q.subject, q.predicate)

private theorem sourceCandidates (s : Storage) (q : matching_kernel.Query) (o : Order)
    (selected : selectOrder (decodeQuery q) = o) :
    let (a, b, c) := rawBounds q o
    let idx := s.index o
    (if a.isNone then resolved s.quads s.bitmap idx else
      window s.quads s.bitmap idx
        (startOf (resolved s.quads s.bitmap idx) (orderCode o) a b c)
        (endOf (resolved s.quads s.bitmap idx) (orderCode o) a b c)) =
      candidates (decodeQuery q) s.model := by
  obtain ⟨a,b,c, h⟩ : ∃ a b c, rawBounds q o = (a,b,c) := by
    rcases rawBounds q o with ⟨a,b,c⟩
    exact ⟨a,b,c,rfl⟩
  have hb : bounds o (decodeQuery q) = (a.map word, b.map word, c.map word) := by
    cases o <;> simpa [bounds, decodeQuery, rawBounds] using
      congrArg (fun (x : Option U32 × Option U32 × Option U32) =>
        (x.1.map word, x.2.1.map word, x.2.2.map word)) h
  have low := lowRaw_ok o (decodeQuery q) a b c hb
  have high := highRaw_ok o (decodeQuery q) a b c hb
  have lp : boundPred (orderCode o) (lowRaw a b c) false =
      (fun row => decide (rowRank o row < rankKey (lowKey o (decodeQuery q)))) := by
    funext row
    simp [boundPred, low]
  have hp : boundPred (orderCode o) (highRaw a b c) true =
      (fun row => decide (rowRank o row ≤ rankKey (highKey o (decodeQuery q)))) := by
    funext row
    simp [boundPred, high]
  simp [h, candidates, selected, hb, Storage.model, window, startOf, endOf, lp, hp]

def init (s : Storage) (q : matching_kernel.Query) : Result matching_kernel.Matches :=
  matching_kernel.matching s.quads s.bitmap s.spo s.pos s.osp q

theorem init_correct (s : Storage) (q : matching_kernel.Query) (valid : s.Valid) :
    init s q ⦃ m =>
      m.quads = s.quads ∧ m.asserted = s.bitmap ∧
      m.permutation = s.index (selectOrder (decodeQuery q)) ∧ m.query = q ∧
      m.end.val ≤ m.permutation.val.length ∧
      remaining m = candidates (decodeQuery q) s.model ⦄ := by
  have build (o : Order) (chosen : selectOrder (decodeQuery q) = o) :
      (do
        let (a,b,c) := rawBounds q o
        let idx := s.index o
        let (start, stop) ← matching_kernel.range s.quads idx (orderCode o) a b c
        Result.ok ({
          quads := s.quads, asserted := s.bitmap, permutation := idx,
          cursor := start, «end» := stop, query := q } : matching_kernel.Matches)) ⦃ m =>
        m.quads = s.quads ∧ m.asserted = s.bitmap ∧
        m.permutation = s.index (selectOrder (decodeQuery q)) ∧ m.query = q ∧
        m.end.val ≤ m.permutation.val.length ∧
        remaining m = candidates (decodeQuery q) s.model ⦄ := by
    dsimp only
    have sorted := (valid.1.2 o).2
    apply Aeneas.Std.WP.spec_bind (k := fun pair =>
      .ok (matching_kernel.Matches.mk s.quads (s.index o) s.bitmap pair.1 pair.2 q))
      (range_source s.quads s.bitmap (s.index o) (orderCode o)
      (rawBounds q o).1 (rawBounds q o).2.1 (rawBounds q o).2.2 (valid.2 o)
      (by simpa [Storage.model] using sorted))
    rintro ⟨start, stop⟩ ⟨limit, interval⟩
    simp only [Aeneas.Std.WP.spec_ok, remaining, chosen, true_and]
    exact ⟨limit, interval.trans (sourceCandidates s q o chosen)⟩
  unfold init matching_kernel.matching
  simp only [core.option.Option.is_some, select_eq, Aeneas.Std.bind_ok]
  cases h : selectOrder (decodeQuery q) <;>
    simpa [h, orderCode, Storage.index, rawBounds] using build _ h

def run (s : Storage) (q : matching_kernel.Query) : Result (List (Nat × PackMatching.Quad)) := do
  let m ← init s q
  drain (m.permutation.val.length + 1) m

/-- The actual Rust initializer and repeated calls to its Iterator::next,
    translated from the production module, have the independent scan result.
    Success includes reaching None with sufficient fuel for any finite index. -/
theorem matching_source_refines_scan (s : Storage) (q : matching_kernel.Query) (valid : s.Valid) :
    run s q ⦃ result =>
      result.Perm ((fullScan (decodeQuery q) s.model).map observe) ⦄ := by
  unfold run
  apply Aeneas.Std.WP.spec_bind (init_correct s q valid)
  intro m h
  obtain ⟨hq, _, hp, hquery, limit, rest⟩ := h
  have inside : InBounds m.quads m.permutation := by
    rw [hq, hp]
    exact valid.2 _
  have enough : (remaining m).length < m.permutation.val.length + 1 := by
    apply Nat.lt_succ_of_le
    unfold remaining window
    calc
      _ ≤ ((resolved m.quads m.asserted m.permutation).drop m.cursor.val).length :=
        List.length_take_le' _ _
      _ ≤ (resolved m.quads m.asserted m.permutation).length :=
        (List.drop_sublist _ _).length_le
      _ = _ := by simp [resolved]
  have d := drain_correct (m.permutation.val.length + 1) m inside limit enough
  apply Aeneas.Std.WP.spec_mono d
  intro result resultEq
  have covered : (remaining m).length ≤ m.permutation.val.length + 1 := Nat.le_of_lt enough
  rw [resultEq, collect_eq_filter _ _ _ covered, hquery, rest]
  have theoremModel := matchingAll_perm_fullScan (decodeQuery q) s.model valid.1
  unfold matchingAll at theoremModel
  rw [collect_eq_filter _ _ _ (Nat.le_succ _)] at theoremModel
  exact theoremModel.map observe

def Storage.ofPack (p : ontokiln_pack.v4.PackV4) : Storage :=
  ⟨alloc.vec.Vec.deref p.quads, alloc.vec.Vec.deref p.asserted,
    alloc.vec.Vec.deref p.spo, alloc.vec.Vec.deref p.pos, alloc.vec.Vec.deref p.osp⟩

/-- Only the proof driver is written in Lean. The initializer and each call
    to Iterator::next below are captured from the actual public Rust path. -/
def runPack (p : ontokiln_pack.v4.PackV4) (q : matching_kernel.Query) :
    Result (List (Nat × PackMatching.Quad)) := do
  let m ← ontokiln_pack.v4.matching.PackV4.matching p
    q.subject q.predicate q.object q.graph q.view
  drain (m.permutation.val.length + 1) m

theorem pack_v4_matching_refines_scan (p : ontokiln_pack.v4.PackV4) (q : matching_kernel.Query)
    (valid : (Storage.ofPack p).Valid) :
    runPack p q ⦃ result =>
      result.Perm ((fullScan (decodeQuery q) (Storage.ofPack p).model).map observe) ⦄ :=
  matching_source_refines_scan (Storage.ofPack p) q valid

/-- info: 'PackMatching.Source.pack_v4_matching_refines_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pack_v4_matching_refines_scan

end PackMatching.Source
