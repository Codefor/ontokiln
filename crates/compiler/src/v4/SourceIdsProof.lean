import Lean.Util.CollectAxioms
import Lean.Elab.Command
import CompilerRust
import crates.compiler.src.v4.source_ids

open Aeneas Aeneas.Std ontokiln_compiler.v4
open scoped Aeneas

namespace SourceIds.Source

variable {T D I Q C : Type}

def Stream {A : Type} (it : source_ids.Items I A) (items : I → List A) : Prop :=
  ∀ i, it.take_next i ⦃ p =>
    match p.1 with
    | none => items i = []
    | some x => items i = x :: items p.2 ⦄

abbrev Key := Usize × U32
abbrev TableView (T : Type) := Index T U8 Key

def word (w : source_ids.Word T) : Word T U8 Key :=
  ⟨w.text, w.tag, w.document, w.local⟩

/-- The table contains equally long vocabulary and kind vectors and
    preallocated document mappings. Only valid local slots are written. -/
structure TableLaw (tb : source_ids.Table D T) (see : D → TableView T)
    (valid : D → Prop) (slot : Key → Prop) : Prop where
  last : ∀ d, valid d → ∀ t, tb.last_is d t ⦃ b =>
    b = true ↔ lastText (see d).entries = some t ⦄
  append : ∀ d, valid d → (see d).entries.length < 4294967294 → ∀ t tag,
    tb.append d t tag ⦃ d' =>
    valid d' ∧ see d' = { see d with entries := (see d).entries ++ [(t, tag)] } ⦄
  write : ∀ d, valid d → ∀ doc idx id, slot (doc,idx) → tb.write d doc idx id ⦃ d' =>
    valid d' ∧ see d' = put (see d) (doc,idx) id.val ⦄

section
variable [DecidableEq T] {it : source_ids.Items I (source_ids.Word T)}
    {items : I → List (source_ids.Word T)} {tb : source_ids.Table D T}
    {see : D → TableView T} {valid : D → Prop} {slot : Key → Prop}

private theorem alloc_loop (iter : Stream it items) (law : TableLaw tb see valid slot)
    (i : I) (d : D) (size : U32) (ok : valid d) (len : (see d).entries.length = size.val)
    (bounded : size.val < 4294967295)
    (legal : ∀ w ∈ items i, slot (w.document, w.local)) :
    source_ids.allocate_loop it tb i d size ⦃ r =>
      r.map see = index (see d) ((items i).map word) ⦄ := by
  rw [source_ids.allocate_loop.eq_def]
  apply Aeneas.Std.WP.spec_bind (iter i)
  rintro ⟨opt, tail⟩ read
  cases opt with
  | none =>
    change items i = [] at read
    simp [read, index, len, bounded]
  | some w =>
    change items i = w :: items tail at read
    rw [read] at legal ⊢
    have here := legal w List.mem_cons_self
    have rest := fun v hv => legal v (List.mem_cons_of_mem w hv)
    have smaller : (items tail).length < (items i).length := by simp [read]
    have next : index (see d) ((w :: items tail).map word) =
        index (insert (see d) (word w)) ((items tail).map word) := rfl
    rw [next]
    apply Aeneas.Std.WP.spec_bind (law.last d ok w.text)
    intro b last
    split
    · rename_i same
      have eq := last.mp same
      have pos : 0 < size.val := by
        by_cases h : size.val = 0
        · have empty : (see d).entries = [] := List.eq_nil_of_length_eq_zero (len.trans h)
          simp [lastText, empty] at eq
        · omega
      step as ⟨id, pred⟩
      apply Aeneas.Std.WP.spec_bind (law.write d ok _ _ id here)
      rintro d' ⟨ok', updated⟩
      have matchNext : insert (see d) (word w) = see d' := by
        simp [insert, word, eq, updated, len, pred]
      rw [matchNext]
      exact alloc_loop iter law tail d' size ok' (by rw [updated]; exact len) bounded rest
    · rename_i diff
      have different : lastText (see d).entries ≠ some w.text := mt last.mpr diff
      have limit : U32.rMax = 4294967295 := by decide
      step as ⟨max, maxEq⟩
      split
      · rename_i full
        have excess := grows (insert (see d) (word w)) ((items tail).map word)
        have no : ¬ ((List.map word (items tail)).foldl insert
            (insert (see d) (word w))).entries.length < 4294967295 := by
          have amount : (insert (see d) (word w)).entries.length = 4294967295 := by
            simp [insert, word, different, put, len, full, maxEq, limit]
          omega
        simp [index, no]
      · rename_i space
        have spare : size.val < 4294967294 := by
          have distinct : size.val ≠ max.val := by simpa only [UScalar.eq_equiv] using space
          omega
        apply Aeneas.Std.WP.spec_bind (law.append d ok (by omega) w.text w.tag)
        rintro longer ⟨good, appended⟩
        step as ⟨count, succ⟩
        step as ⟨id, pred⟩
        apply Aeneas.Std.WP.spec_bind (law.write longer good _ _ id here)
        rintro d' ⟨ok', updated⟩
        have matchNext : insert (see d) (word w) = see d' := by
          simp [insert, word, different, updated, appended, len, pred, succ]
        rw [matchNext]
        exact alloc_loop iter law tail d' count ok'
          (by simp [updated, put, appended, len, succ]) (by omega) rest
termination_by (items i).length

theorem allocate_correct (iter : Stream it items) (law : TableLaw tb see valid slot)
    (i : I) (d : D) (ok : valid d) (empty : (see d).entries = [])
    (legal : ∀ w ∈ items i, slot (w.document, w.local)) :
    source_ids.allocate it tb i d ⦃ r => r.map see = index (see d) ((items i).map word) ⦄ := by
  exact alloc_loop iter law i d 0#u32 ok (by rw [empty]; rfl) (by decide) legal

/-- Given the unique local slots produced by enumeration, the final
    dictionary resolves every occurrence, including non-adjacent documents. -/
theorem allocate_resolves (iter : Stream it items) (law : TableLaw tb see valid slot)
    (i : I) (d : D) (ok : valid d) (empty : (see d).entries = [])
    (legal : ∀ w ∈ items i, slot (w.document, w.local))
    (unique : (((items i).map word).map Word.slot).Nodup) :
    source_ids.allocate it tb i d ⦃ r =>
      ∀ output, r = some output → ∀ w ∈ items i, resolves (see output) (word w) ⦄ := by
  apply Aeneas.Std.WP.spec_mono (allocate_correct iter law i d ok empty legal)
  intro r obs output present w hw
  rw [present, Option.map_some, index] at obs
  split at obs
  · rw [Option.some.inj obs]
    exact all_resolve _ _ unique _ (List.mem_map_of_mem hw)
  · contradiction

end

abbrev Batch (Q : Type) := alloc.vec.Vec Q × U32

def batch (p : Batch Q) : List Q × U32 := (p.1.val, p.2)

structure ColumnLaw (col : source_ids.Columns C Q) (data : C → List Q) (ids : C → List U32) :
    Prop where
  repeat_id : ∀ c d (n : Usize), (ids c).length + n.val ≤ Usize.max →
    col.«repeat» c d n ⦃ r =>
    data r = data c ∧ ids r = ids c ++ List.replicate n.val d ⦄
  extend : ∀ c (qs : alloc.vec.Vec Q), (data c).length + qs.val.length ≤ Usize.max →
    col.extend c qs ⦃ r => data r = data c ++ qs.val ∧ ids r = ids c ⦄

variable {docs : source_ids.Items I (Batch Q)} {batches : I → List (Batch Q)}
    {col : source_ids.Columns C Q} {data : C → List Q} {ids : C → List U32}

def width (xs : List (Batch Q)) := (xs.map (fun p => p.1.val.length)).sum

private theorem flatten_loop (iter : Stream docs batches) (law : ColumnLaw col data ids)
    (i : I) (c : C)
    (room : (data c).length + width (batches i) ≤ Usize.max)
    (roomIds : (ids c).length + width (batches i) ≤ Usize.max) :
    source_ids.flatten_loop docs col i c ⦃ r =>
      data r = data c ++ ((batches i).map batch).flatMap Prod.fst ∧
      ids r = ids c ++ ((batches i).map batch).flatMap
        (fun p => List.replicate p.1.length p.2) ⦄ := by
  rw [source_ids.flatten_loop.eq_def]
  apply Aeneas.Std.WP.spec_bind (iter i)
  rintro ⟨opt, tail⟩ read
  cases opt with
  | none =>
    change batches i = [] at read
    simp [read]
  | some p =>
    rcases p with ⟨qs,doc⟩
    change batches i = (qs,doc) :: batches tail at read
    have smaller : (batches tail).length < (batches i).length := by simp [read]
    have len : width (batches i) = qs.val.length + width (batches tail) := by simp [width, read]
    rw [len] at room roomIds
    have num : (alloc.vec.Vec.len qs).val = qs.val.length := rfl
    apply Aeneas.Std.WP.spec_bind (law.repeat_id c doc (alloc.vec.Vec.len qs) (by omega))
    rintro c' ⟨old, more⟩
    apply Aeneas.Std.WP.spec_bind (law.extend c' qs (by rw [old]; omega))
    rintro c'' ⟨longer, same⟩
    apply Aeneas.Std.WP.spec_mono (flatten_loop iter law tail c''
      (by rw [longer, old, List.length_append]; omega)
      (by rw [same, more, List.length_append, List.length_replicate, num]; omega))
    rintro r ⟨values, sources'⟩
    simp [read, values, longer, old, sources', same, more, batch, alloc.vec.Vec.len]
termination_by (batches i).length

theorem flatten_correct (iter : Stream docs batches) (law : ColumnLaw col data ids)
    (i : I) (c : C) (empty : data c = []) (noneYet : ids c = [])
    (room : width (batches i) ≤ Usize.max) :
    source_ids.flatten docs col i c ⦃ r =>
      data r = (facts ((batches i).map batch)).map Prod.fst ∧
      ids r = (facts ((batches i).map batch)).map Prod.snd ⦄ := by
  obtain ⟨left,right⟩ := sources ((batches i).map batch)
  simpa only [source_ids.flatten, empty, noneYet, List.nil_append, left, right]
    using flatten_loop iter law i c (by simpa [empty] using room) (by simpa [noneYet] using room)

/-- Standard HashMap length, lookup and entry-or-insert. -/
structure LocalLaw {M : Type} (map : source_ids.Local M T) (count : M → Nat)
    (find : M → T → Option Nat) : Prop where
  len : ∀ m, map.len m ⦃ n => n.val = count m ⦄
  get : ∀ m t, map.get m t ⦃ r => r.map UScalar.val = find m t ⦄
  entry : ∀ m t id, count m < 4294967295 →
    map.get_or_insert m t id ⦃ r =>
      r.1.val = (find m t).getD id.val ∧
      find r.2 t = some r.1.val ∧
      (∀ k, k ≠ t → find r.2 k = find m k) ∧
      count r.2 = count m + (if (find m t).isSome then 0 else 1) ⦄

theorem intern_correct {M : Type} {map : source_ids.Local M T} {count : M → Nat}
    {find : M → T → Option Nat} (law : LocalLaw map count find) (m : M) (t : T) :
    source_ids.intern map m t ⦃ r =>
      r.1.map UScalar.val = localId (find m t) (count m) ∧
      find r.2 t = r.1.map UScalar.val ∧
      (∀ k, k ≠ t → find r.2 k = find m k) ∧
      count r.2 = count m + (if (find m t).isSome || count m ≥ 4294967295 then 0 else 1) ⦄ := by
  unfold source_ids.intern
  apply Aeneas.Std.WP.spec_bind (law.len m)
  intro n size
  have bound : core.num.U32.MAX.val = 4294967295 := by decide
  apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .Usize core.num.U32.MAX (by scalar_tac))
  intro max value
  split
  · have full : 4294967295 ≤ count m := by scalar_tac
    apply Aeneas.Std.WP.spec_bind (law.get m t)
    intro id seen
    rw [Aeneas.Std.WP.spec_ok]
    simp only [seen]
    cases find m t <;> simp [localId, full, Nat.not_lt_of_ge full]
  · have space : count m < 4294967295 := by scalar_tac
    apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .U32 n (by scalar_tac))
    intro id same
    apply Aeneas.Std.WP.spec_bind (law.entry m t id space)
    rintro ⟨v,next⟩ ⟨result, hit, other, length⟩
    change Result.ok (some v, next) ⦃ r =>
      r.1.map UScalar.val = localId (find m t) (count m) ∧
      find r.2 t = r.1.map UScalar.val ∧ (∀ k, k ≠ t → find r.2 k = find m k) ∧
      count r.2 = count m + (if (find m t).isSome || count m ≥ 4294967295 then 0 else 1) ⦄
    rw [Aeneas.Std.WP.spec_ok]
    refine ⟨?_, hit, other, ?_⟩
    · simp only [Option.map_some, result, same, size]
      cases find m t <;> simp [localId, space]
    · simpa [Nat.not_le_of_gt space] using length

open Lean in
run_cmd do
  for n in [``intern_correct, ``allocate_correct, ``allocate_resolves, ``flatten_correct] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {a}"

end SourceIds.Source
