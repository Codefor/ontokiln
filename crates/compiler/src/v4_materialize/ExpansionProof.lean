import CompilerRust
import crates.compiler.src.v4_materialize.expansion

/-! The Rust merge consumes two disjoint, strictly sorted streams. The
adapter supplies individual pulls, comparison and classification of valid
constants. No assumption about the ordering or indices of the output. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open Aeneas.Std.alloc.vec (Vec)
open scoped Aeneas
namespace Expansion.Source

variable {I C E : Type}

def pending (head : Option String) (tail : List String) : List String :=
  match head with
  | some w => w :: tail
  | none => []

private theorem pending_cons (w : String) (tail : List String) :
    pending (some w) tail = w :: tail := rfl

def Stream (it : Words I String) (contents : I → List String) : Prop :=
  ∀ i, it.pull i ⦃ p => contents i = pending p.1 (contents p.2) ⦄

def positions (start : Nat) (old merged : List String) :=
  old.map (fun w => start + rank merged w)

/-- Prefixes of all three vectors are immutable. Only the unprocessed
suffix of the mapping can still be overwritten by a subsequent iteration. -/
def Suffix (tag : String → U8) (xs ys ws : List String) (ks : List U8) (known : List Nat)
    (r : core.result.Result (Expanded String) E) : Prop :=
  ∃ out tail, r = .Ok out ∧ tail.Perm (xs ++ ys) ∧ tail.Pairwise (· < ·) ∧
    out.words.val = ws ++ tail ∧ out.kinds.val = ks ++ tail.map tag ∧
    out.mapping.val.map UScalar.val = known ++ positions ws.length xs tail

private theorem shift (w : String) (xs rest : List String) (n : Nat)
    (prior : ∀ t ∈ xs, w < t) :
    positions n xs (w :: rest) = positions (n + 1) xs rest := by
  apply List.map_congr_left
  intro t ht
  have ne : w ≠ t := _root_.Std.ne_of_lt (prior t ht)
  simp [rank, ne]; omega

private theorem old_step {tag : String → U8} {xs ys ws : List String} {ks : List U8}
    {known : List Nat} {r : core.result.Result (Expanded String) E} (w : String)
    (prior : ∀ t ∈ xs ++ ys, w < t)
    (post : Suffix tag xs ys (ws ++ [w]) (ks ++ [tag w]) (known ++ [ws.length]) r) :
    Suffix tag (w :: xs) ys ws ks known r := by
  obtain ⟨out, tail, result, perm, order, words, kinds, ids⟩ := post
  refine ⟨out, w :: tail, result, perm.cons w,
    List.pairwise_cons.mpr ⟨fun t ht => prior t (perm.mem_iff.mp ht), order⟩, ?_, ?_, ?_⟩
  · simpa using words
  · simpa using kinds
  · have step : positions ws.length (w :: xs) (w :: tail) =
        ws.length :: positions (ws.length + 1) xs tail := by
      change (ws.length + rank (w :: tail) w) :: positions _ xs _ = _
      rw [shift w xs tail _ (fun t ht => prior t (List.mem_append_left _ ht))]
      simp [rank]
    simpa [step] using ids

private theorem new_step {tag : String → U8} {xs ys ws : List String} {ks : List U8}
    {known : List Nat} {r : core.result.Result (Expanded String) E} (w : String)
    (prior : ∀ t ∈ xs ++ ys, w < t)
    (post : Suffix tag xs ys (ws ++ [w]) (ks ++ [tag w]) known r) :
    Suffix tag xs (w :: ys) ws ks known r := by
  obtain ⟨out, tail, result, perm, order, words, kinds, ids⟩ := post
  refine ⟨out, w :: tail, result, (perm.cons w).trans List.perm_middle.symm,
    List.pairwise_cons.mpr ⟨fun t ht => prior t (perm.mem_iff.mp ht), order⟩, ?_, ?_, ?_⟩
  · simpa using words
  · simpa using kinds
  · rw [shift w xs tail _ (fun t ht => prior t (List.mem_append_left _ ht))]
    simpa using ids

private theorem smaller {x y : String} {ys : List String} (h : x < y)
    (ord : (y :: ys).Pairwise (· < ·)) : ∀ t ∈ y :: ys, x < t := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | mem
  · exact h
  · exact _root_.Std.lt_trans h ((List.pairwise_cons.mp ord).1 _ mem)

private theorem write_slot (mapping : Vec U32) (i : Usize) (v : U32)
    (hi : i.val < mapping.val.length) :
    (((mapping.set i v).val.take (i.val + 1)).map UScalar.val) =
      (mapping.val.take i.val).map UScalar.val ++ [v.val] := by
  rw [alloc.vec.Vec.set_val_eq, List.take_succ_eq_append_getElem (by simpa using hi),
    List.getElem_set_self, List.take_set_of_le (Nat.le_refl _), List.map_append]
  rfl

variable {a : Words I String} {b : Words C String} {sp : Spelling String E}
    {left : I → List String} {right : C → List String} {tag : String → U8}

set_option maxHeartbeats 1200000 in
private theorem loop (read : Stream a left) (more : Stream b right)
    (compare : ∀ x y, sp.before x y = .ok (decide (x < y)))
    (cur : Option String) (i : I) (labels : Slice U8) (c : C)
    (ws : Vec String) (ks : Vec U8) (ids : Vec U32) (idx : Usize) (next : Option String)
    (classify : ∀ s ∈ pending next (right c), sp.parse_kind s = .ok (.Ok (tag s)))
    (ordered : (pending cur (left i)).Pairwise (· < ·))
    (added : (pending next (right c)).Pairwise (· < ·))
    (separate : ∀ s ∈ pending cur (left i), s ∉ pending next (right c))
    (aligned : ws.val.length = ks.val.length)
    (marks : labels.val.drop idx.val = (pending cur (left i)).map tag)
    (slots : ids.val.length = idx.val + (pending cur (left i)).length)
    (room : ws.val.length + (pending cur (left i)).length + (pending next (right c)).length ≤ Usize.max)
    (fits : ws.val.length + (pending cur (left i)).length + (pending next (right c)).length < 4294967295) :
    expand_terms_loop sp a b cur i labels c ws ks ids idx next ⦃ r =>
      Suffix tag (pending cur (left i)) (pending next (right c)) ws.val ks.val
        ((ids.val.take idx.val).map UScalar.val) r ⦄ := by
  have takeNew (w : String) (eq : next = some w)
      (prior : ∀ t ∈ pending cur (left i), w < t) :
      (do
        let ks' ← alloc.vec.Vec.push ks (tag w)
        let ws' ← alloc.vec.Vec.push ws w
        let (ny, c') ← b.pull c
        expand_terms_loop sp a b cur i labels c' ws' ks' ids idx ny) ⦃ r =>
        Suffix tag (pending cur (left i)) (pending next (right c)) ws.val ks.val
          ((ids.val.take idx.val).map UScalar.val) r ⦄ := by
    subst next
    simp only [pending_cons, List.length_cons] at added separate classify room fits ⊢
    obtain ⟨later, rest⟩ := List.pairwise_cons.mp added
    apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec ks (tag w) (by omega))
    intro ks' hk
    apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec ws w (by omega))
    intro ws' hw
    apply Aeneas.Std.WP.spec_bind (more c)
    rintro ⟨ny, c'⟩ pushed
    change right c = pending ny (right c') at pushed
    have sep (s) (hs : s ∈ pending cur (left i)) : s ∉ right c :=
      fun h => separate s hs (List.mem_cons_of_mem _ h)
    have dec : (pending cur (left i)).length + (pending ny (right c')).length <
        (pending cur (left i)).length + (pending (some w) (right c)).length := by
      rw [← pushed]; simp [pending_cons]
    apply Aeneas.Std.WP.spec_mono (loop read more compare cur i labels c' ws' ks' ids idx ny
      (by rw [← pushed]; exact fun s hs => classify s (List.mem_cons_of_mem _ hs))
      ordered (pushed ▸ rest) (by rw [← pushed]; exact sep)
      (by simp [hw, hk, aligned]) marks slots
      (by rw [hw, ← pushed]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      (by rw [hw, ← pushed]; simp only [List.length_append, List.length_cons, List.length_nil]; omega))
    intro r post
    rw [← pushed, hw, hk] at post
    exact new_step w (fun t ht => (List.mem_append.mp ht).elim (prior t) (later t)) post
  have takeOld (w : String) (eq : cur = some w)
      (prior : ∀ t ∈ pending next (right c), w < t) :
      (do
        let (_, back) ← alloc.vec.Vec.index_mut_usize ids idx
        let n ← lift (UScalar.cast .U32 (alloc.vec.Vec.len ws))
        let ws' ← alloc.vec.Vec.push ws w
        let k ← Slice.index_usize labels idx
        let ks' ← alloc.vec.Vec.push ks k
        let j ← idx + 1#usize
        let (nx, i') ← a.pull i
        expand_terms_loop sp a b nx i' labels c ws' ks' (back n) j next) ⦃ r =>
        Suffix tag (pending cur (left i)) (pending next (right c)) ws.val ks.val
          ((ids.val.take idx.val).map UScalar.val) r ⦄ := by
    subst cur
    simp only [pending_cons, List.length_cons, List.map_cons] at ordered separate marks slots room fits ⊢
    obtain ⟨later, rest⟩ := List.pairwise_cons.mp ordered
    have bound : idx.val < ids.val.length := by omega
    have valid : idx.val < labels.val.length := by
      have := congrArg List.length marks
      simp at this
      omega
    have atMark := marks
    rw [List.drop_eq_getElem_cons valid, List.cons.injEq] at atMark
    have lt : idx.val < Usize.max := Nat.lt_of_lt_of_le bound ids.property
    apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec ids idx bound)
    rintro ⟨_, back⟩ ⟨_, hb⟩
    subst back
    apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .U32 (alloc.vec.Vec.len ws)
      (by simp [alloc.vec.Vec.len]; scalar_tac))
    intro n hn
    apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec ws w (by omega))
    intro ws' hw
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec labels idx valid)
    intro k h
    have same : k = tag w := h.trans atMark.1
    rw [same]
    apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec ks (tag w) (by omega))
    intro ks' hk
    apply Aeneas.Std.WP.spec_bind (UScalar.add_spec (x := idx) (y := 1#usize) (by scalar_tac))
    intro j hj
    change j.val = idx.val + 1 at hj
    apply Aeneas.Std.WP.spec_bind (read i)
    rintro ⟨nx, i'⟩ pulled
    change left i = pending nx (left i') at pulled
    have dec : (pending nx (left i')).length + (pending next (right c)).length <
        (pending (some w) (left i)).length + (pending next (right c)).length := by
      rw [← pulled]; simp [pending_cons]
    apply Aeneas.Std.WP.spec_mono (loop read more compare nx i' labels c ws' ks' (ids.set idx n) j next
      classify (pulled ▸ rest) added (by rw [← pulled]; exact fun s hs => separate s (List.mem_cons_of_mem _ hs)) (by simp [hw, hk, aligned])
      (by rw [hj, ← pulled]; exact atMark.2)
      (by simp [hj, ← pulled, slots, Nat.add_assoc, Nat.add_comm])
      (by rw [hw, ← pulled]; simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      (by rw [hw, ← pulled]; simp only [List.length_append, List.length_cons, List.length_nil]; omega))
    intro r post
    rw [← pulled, hw, hk, hj, write_slot ids idx n bound, hn] at post
    exact old_step w (fun t ht => (List.mem_append.mp ht).elim (later t) (prior t)) post
  rw [expand_terms_loop.eq_def]
  cases cur with
  | none =>
    cases next with
    | none =>
      rw [Aeneas.Std.WP.spec_ok]
      simp [pending] at slots
      exact ⟨_, [], rfl, .refl _, by simp, by simp, by simp, by simp [positions, pending, ← slots]⟩
    | some w =>
      have h := classify w List.mem_cons_self
      simp only [core.option.Option.expect, Result.ofOption, Aeneas.Std.bind_ok, h,
        core.result.Result.Insts.CoreOpsTry.branch]
      exact takeNew w rfl (by simp [pending])
  | some w =>
    cases next with
    | none =>
      simp only [alloc.vec.Vec.index_mut_slice_index]
      exact takeOld w rfl (by simp [pending])
    | some y =>
      simp only [compare, Aeneas.Std.bind_ok]
      split
      · rename_i yes
        have h := classify y List.mem_cons_self
        simp only [core.option.Option.expect, Result.ofOption, Aeneas.Std.bind_ok, h,
          core.result.Result.Insts.CoreOpsTry.branch]
        exact takeNew y rfl (smaller (of_decide_eq_true yes) ordered)
      · rename_i no
        have neq : w ≠ y := fun eq => separate w List.mem_cons_self (by simp [pending, eq])
        have prior := _root_.Std.lt_of_le_of_ne
          (_root_.Std.not_lt.mp (mt decide_eq_true no)) neq
        simp only [alloc.vec.Vec.index_mut_slice_index]
        exact takeOld w rfl (smaller prior added)
termination_by (pending cur (left i)).length + (pending next (right c)).length


def tagged (tag : String → U8) (xs : List String) := xs.map (fun w => (w, tag w))

def Built (tag : String → U8) (xs ys : List String) (out : Expanded String) : Prop :=
  out.kinds.val = out.words.val.map tag ∧
  Exact (tagged tag xs) (tagged tag ys) (tagged tag out.words.val) (out.mapping.val.map UScalar.val)

theorem expand_exact (read : Stream a left) (more : Stream b right)
    (compare : ∀ x y, sp.before x y = .ok (decide (x < y)))
    (i : I) (labels : Slice U8) (c : C) (init : Expanded String)
    (classify : ∀ s ∈ right c, sp.parse_kind s = .ok (.Ok (tag s)))
    (ordered : (left i).Pairwise (· < ·)) (added : (right c).Pairwise (· < ·))
    (separate : ∀ s ∈ left i, s ∉ right c)
    (marks : labels.val = (left i).map tag) (slots : init.mapping.val.length = (left i).length)
    (empty : init.words.val = []) (noTags : init.kinds.val = [])
    (room : (left i).length + (right c).length ≤ Usize.max)
    (fits : (left i).length + (right c).length < 4294967295) :
    expand_terms sp a b i labels c init ⦃ r => ∃ out, r = .Ok out ∧
      Built tag (left i) (right c) out ⦄ := by
  unfold expand_terms
  apply Aeneas.Std.WP.spec_bind (read i)
  rintro ⟨x, i'⟩ hx
  apply Aeneas.Std.WP.spec_bind (more c)
  rintro ⟨y, c'⟩ hy
  change left i = pending x (left i') at hx
  change right c = pending y (right c') at hy
  have z : (0#usize).val = 0 := rfl
  apply Aeneas.Std.WP.spec_mono (loop read more compare x i' labels c'
    init.words init.kinds init.mapping 0#usize y (tag := tag)
    (by rwa [← hy]) (by rwa [← hx]) (by rwa [← hy]) (by rwa [← hx, ← hy])
    (by simp [empty, noTags]) (by simpa [← hx, z] using marks)
    (by simp [slots, ← hx, z]) (by simpa [empty, ← hx, ← hy] using room)
    (by simpa [empty, ← hx, ← hy] using fits))
  rintro r ⟨out, tail, ok, perm, order, words, kinds, ids⟩
  rw [← hx, ← hy] at perm
  rw [← hx] at ids
  simp only [empty, noTags, List.nil_append] at words kinds
  refine ⟨out, ok, by rw [words, kinds], ?_, ?_, ?_⟩
  · rw [words, tagged, tagged, tagged, ← List.map_append]
    exact perm.map _
  · simpa [tagged, words, Function.comp_def] using order
  · simpa [tagged, words, Function.comp_def, z, empty, positions] using ids

theorem ranks {xs ys : List String} {out : Expanded String} (done : Built tag xs ys out) :
    out.words.val.Perm (xs ++ ys) ∧ out.words.val.Pairwise (· < ·) ∧
    out.mapping.val.map UScalar.val = xs.map (out.words.val.idxOf ·) := by
  obtain ⟨_, perm, ordered, ids⟩ := done
  simpa [tagged, rank, Function.comp_def] using And.intro (perm.map Prod.fst) (And.intro ordered ids)

end Expansion.Source
