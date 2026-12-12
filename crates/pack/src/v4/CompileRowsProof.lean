import Lean.Util.CollectAxioms
import Lean.Elab.Command
import PackWireRust
import crates.pack.src.v4.compile_rows

open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas

namespace CompileRows.Source

abbrev Quad := List U32
abbrev Output := Columns Quad U32

def row (s : Statement) : Row Quad U32 := ⟨s.quad.val, s.asserted, s.sources.val⟩

def view (c : compile_rows.Columns) : Output :=
  ⟨c.quads.val.map (·.val), c.flags.val, c.offsets.val.map UScalar.val, c.ids.val⟩

def sorted (xs : List U32) := xs.mergeSort fun a b => decide (a.val ≤ b.val)
def canonical (xs : List U32) := (sorted xs).eraseDups

theorem member (d : U32) (xs : List U32) : d ∈ canonical xs ↔ d ∈ xs := by
  simp [canonical, sorted]

variable {I : Type} {input : compile_rows.Input I} {items : I → List Statement}

structure Operations (input : compile_rows.Input I) (items : I → List Statement) : Prop where
  next : ∀ i, input.take_next i ⦃ p =>
    match p.1 with
    | none => items i = []
    | some x => items i = x :: items p.2 ⦄
  same : ∀ a b, input.equal a b ⦃ r => r = true ↔ a.val = b.val ⦄
  append : ∀ (a b : alloc.vec.Vec U32), a.val.length + b.val.length ≤ Usize.max →
    input.extend a b ⦃ r => r.val = a.val ++ b.val ⦄
  sort : ∀ v, input.sort v ⦃ r => r.val = sorted v.val ⦄
  dedup : ∀ (v : alloc.vec.Vec U32) xs, v.val = sorted xs →
    input.dedup v ⦃ r => r.val = canonical xs ∧ r.val.length ≤ xs.length ⦄

structure Room (c : compile_rows.Columns) (n m : Nat) : Prop where
  quads : c.quads.val.length + n ≤ Usize.max
  flags : c.flags.val.length + n ≤ Usize.max
  offsets : c.offsets.val.length + n ≤ Usize.max
  ids : c.ids.val.length + m ≤ Usize.max

private theorem emit_correct (ops : Operations input items) (c : compile_rows.Columns)
    (s : Statement) (n m : Nat) (room : Room c (1+n) (s.sources.val.length + m)) :
    compile_rows.emit input c s ⦃ out =>
      view out = emit canonical (view c) (row s) ∧ Room out n m ⦄ := by
  obtain ⟨q,f,o,d⟩ := room
  unfold compile_rows.emit
  apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec c.quads s.quad (by omega))
  intro quads quadsEq
  apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec c.flags s.asserted (by omega))
  intro flags flagsEq
  apply Aeneas.Std.WP.spec_bind (ops.sort s.sources)
  intro ordered orderEq
  apply Aeneas.Std.WP.spec_bind (ops.dedup ordered _ orderEq)
  rintro unique ⟨uniqueEq, bound⟩
  apply Aeneas.Std.WP.spec_bind (ops.append c.ids unique (by omega))
  intro ids idsEq
  apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .U64 (alloc.vec.Vec.len ids)
    (by
      rw [UScalar.max_UScalarTy_U64_eq]
      have platform : Usize.max ≤ U64.max := by
        rcases Usize.bounds_eq with h | h <;> rw [h]
        · simp [U32.max_eq, U64.max_eq]
      exact Nat.le_trans (by scalar_tac : (alloc.vec.Vec.len ids).val ≤ Usize.max) platform))
  intro stop stopEq
  apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec c.offsets stop (by omega))
  intro offsets offsetsEq
  rw [Aeneas.Std.WP.spec_ok]
  constructor
  · simp [view, emit, row, quadsEq, flagsEq, offsetsEq, stopEq, alloc.vec.Vec.len, idsEq, uniqueEq]
  · constructor <;> simp only [quadsEq, flagsEq, offsetsEq, idsEq, List.length_append,
      List.length_singleton] <;> omega

private def size (xs : List Statement) := (xs.flatMap (fun s => s.sources.val)).length

private def finish (c : compile_rows.Columns) (s : Statement) (xs : List Statement) :=
  (merge (some (row s)) (xs.map row)).foldl (emit canonical) (view c)

private theorem loop_correct (ops : Operations input items) (i : I) (c : compile_rows.Columns)
    (s : Statement) (room : Room c (1+(items i).length) (s.sources.val.length + size (items i))) :
    compile_rows.compact_loop input i c s ⦃ p =>
      emit canonical (view p.1) (row p.2) = finish c s (items i) ∧
      Room p.1 (1+0) (p.2.sources.val.length + 0) ⦄ := by
  rw [compile_rows.compact_loop.eq_def]
  apply Aeneas.Std.WP.spec_bind (ops.next i)
  rintro ⟨opt, tail⟩ read
  cases opt with
  | none =>
    change items i = [] at read
    rw [read] at room ⊢
    change Result.ok (c, s) ⦃ p => emit canonical (view p.1) (row p.2) = finish c s [] ∧
      Room p.1 (1+0) (p.2.sources.val.length + 0) ⦄
    rw [Aeneas.Std.WP.spec_ok]
    exact ⟨rfl, room⟩
  | some x =>
    change items i = x :: items tail at read
    rw [read] at room ⊢
    have smaller : (items tail).length < (items i).length := by simp [read]
    have count : size (x :: items tail) = x.sources.val.length + size (items tail) := by
      simp [size]
    rw [List.length_cons, count] at room
    apply Aeneas.Std.WP.spec_bind (ops.same s.quad x.quad)
    intro b test
    split
    · rename_i yes
      have eq := test.mp yes
      have bound := room.ids
      apply Aeneas.Std.WP.spec_bind (ops.append s.sources x.sources (by omega))
      intro ids joined
      let next := {s with asserted := s.asserted || x.asserted, sources := ids}
      have same : row next = combine (row s) (row x) := by simp [next, row, combine, joined]
      have ok : Room c (1+(items tail).length) (next.sources.val.length + size (items tail)) := by
        obtain ⟨a,b,c,d⟩ := room
        constructor <;> (try simp only [next, joined, List.length_append]) <;> omega
      apply Aeneas.Std.WP.spec_mono (loop_correct ops tail c next ok)
      rintro r ⟨h, enough⟩
      refine ⟨h.trans ?_, enough⟩
      have sameKey : (row s).quad = (row x).quad := eq
      simp only [finish, List.map_cons, merge, sameKey, ↓reduceIte, same]
    · rename_i no
      have apart : (row s).quad ≠ (row x).quad := mt test.mpr no
      have space : Room c (1+(1+(items tail).length))
          (s.sources.val.length + (x.sources.val.length + size (items tail))) := by
        rw [Nat.add_comm 1 (items tail).length]
        exact room
      apply Aeneas.Std.WP.spec_bind (emit_correct ops c s _ _ space)
      rintro c' ⟨emitted, enough⟩
      apply Aeneas.Std.WP.spec_mono (loop_correct ops tail c' x enough)
      rintro r ⟨h, ok⟩
      refine ⟨h.trans ?_, ok⟩
      simp only [finish, List.map_cons, merge, apart, ↓reduceIte, List.foldl_cons, emitted]
termination_by (items i).length

theorem compact_correct (ops : Operations input items) (i : I) (c : compile_rows.Columns)
    (q : c.quads.val = []) (f : c.flags.val = []) (o : c.offsets.val = []) (d : c.ids.val = [])
    (count : (items i).length + 1 ≤ Usize.max) (space : size (items i) ≤ Usize.max) :
    compile_rows.compact input i c ⦃ out =>
      view out = (merge none ((items i).map row)).foldl (emit canonical) empty ⦄ := by
  unfold compile_rows.compact
  apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec c.offsets 0#u64 (by rw [o]; simp; omega))
  intro offsets started
  let initial := { c with offsets := offsets }
  have zero : (0#u64).val = 0 := by decide
  have init : view initial = empty := by simp [view, initial, started, zero, q, f, o, d, empty]
  apply Aeneas.Std.WP.spec_bind (ops.next i)
  rintro ⟨opt,tail⟩ read
  cases opt with
  | none =>
    change items i = [] at read
    rw [read]
    change Result.ok initial ⦃ out => view out = empty ⦄
    rw [Aeneas.Std.WP.spec_ok]
    exact init
  | some x =>
    change items i = x :: items tail at read
    rw [read] at count space ⊢
    rw [List.length_cons] at count
    have room : Room initial (1+(items tail).length) (x.sources.val.length + size (items tail)) := by
      simp [size] at space
      constructor <;> simp [initial, started, q, f, o, d, size] <;> omega
    apply Aeneas.Std.WP.spec_bind (loop_correct ops tail initial x room)
    rintro ⟨last,pending⟩ ⟨done,ready⟩
    apply Aeneas.Std.WP.spec_mono (emit_correct ops last pending 0 0 ready)
    rintro out ⟨result, _⟩
    rw [result]
    unfold finish at done
    rw [init] at done
    exact done

open Lean in
run_cmd do
  for n in [``compact_correct, ``assertions, ``documents, ``layout, ``member] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {a}"

end CompileRows.Source
