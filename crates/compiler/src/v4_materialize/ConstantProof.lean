import RuleRust
import crates.compiler.src.v4_materialize.constants

/-! The stream is the normalized atoms in head/body order. Search and
insertion are specified separately, without assuming which keys are added. -/
open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
namespace RuleConstants.Source

abbrev Atom := Aeneas.Std.Array (rule_ir.Token String) 4#usize

def word : rule_ir.Token String → Option String
  | .Constant s => some s
  | _ => none

def words (a : Atom) := a.val.map word

variable {I D : Type} {stream : constants.Rows I String}
    {dict : constants.Dictionary D String} {rows : I → List Atom}
    {old : List String} {extra : D → List String}

def Stream (stream : constants.Rows I String) (rows : I → List Atom) : Prop :=
  ∀ i, stream.next_row i ⦃ r => match r.1 with
    | none => rows i = []
    | some a => rows i = a :: rows r.2 ⦄

structure Operations (dict : constants.Dictionary D String) (old : List String)
    (extra : D → List String) : Prop where
  search : ∀ d s, dict.known d s ⦃ b => b = true ↔ s ∈ old ⦄
  insert : ∀ d s, dict.insert d s ⦃ out => ∀ t, t ∈ extra out ↔ t = s ∨ t ∈ extra d ⦄
  order : ∀ d, (extra d).Pairwise (· < ·)

variable (cp : core.marker.Copy String) (ops : Operations dict old extra)
include ops

private theorem visit (x : rule_ir.Token String) (d : D) :
    constants.consider cp dict x d ⦃ out => ∀ t, t ∈ extra out ↔
      t ∈ extra d ∨ t ∉ old ∧ word x = some t ⦄ := by
  cases x with
  | Default | Variable => simp [constants.consider, word]
  | Constant k =>
    unfold constants.consider
    apply Aeneas.Std.WP.spec_bind (ops.search d k)
    intro b found
    cases b with
    | true =>
      have member : k ∈ old := found.mp rfl
      simp [word]
      rintro t miss rfl
      exact (miss member).elim
    | false =>
      have miss : k ∉ old := fun h => Bool.false_ne_true (found.mpr h)
      apply Aeneas.Std.WP.spec_mono (ops.insert d k)
      intro out added t
      rw [added, word, Option.some.injEq]
      grind

private theorem atom (a : Atom) (d : D) (i : Usize) :
    constants.collect_loop0_loop0 cp dict d a i ⦃ out => ∀ t, t ∈ extra out ↔
      t ∈ extra d ∨ t ∉ old ∧ some t ∈ (a.val.drop i.val).map word ⦄ := by
  rw [constants.collect_loop0_loop0.eq_def]
  split
  · have fits : i.val < a.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.index_usize_spec a i (by simpa using fits))
    intro x atIndex
    rw [← atIndex]
    apply Aeneas.Std.WP.spec_bind (visit cp ops x d)
    intro next h
    step as ⟨j, advanced⟩
    apply Aeneas.Std.WP.spec_mono (atom a next j)
    intro out done t
    rw [done, advanced, h, List.map_cons, List.mem_cons]
    grind
  · have past : a.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by a.val.length - i.val
decreasing_by scalar_decr_tac

private theorem loop (iter : Stream stream rows) (i : I) (d : D) :
    constants.collect_loop0 cp stream dict i d ⦃ out => ∀ t, t ∈ extra out ↔
      t ∈ extra d ∨ needed old ((rows i).map words) t ⦄ := by
  rw [constants.collect_loop0.eq_def]
  apply Aeneas.Std.WP.spec_bind (iter i)
  rintro ⟨o,j⟩ read
  cases o with
  | none =>
    change rows i = [] at read
    simp [needed, read]
  | some a =>
    change rows i = a :: rows j at read
    apply Aeneas.Std.WP.spec_bind (atom cp ops a d 0#usize)
    intro next h
    apply Aeneas.Std.WP.spec_mono (loop iter j next)
    intro out done t
    rw [done, h, read]
    simp only [needed, List.map_cons, List.flatten_cons, List.mem_append,
      show (0#usize).val = 0 from rfl, List.drop_zero, words]
    tauto
termination_by (rows i).length
decreasing_by simp [read]

theorem collect_exact (iter : Stream stream rows) (i : I) (d : D) (empty : extra d = []) :
    constants.collect cp stream dict i d ⦃ out =>
      (extra out).Pairwise (· < ·) ∧
      ∀ t, t ∈ extra out ↔ needed old ((rows i).map words) t ⦄ := by
  apply Aeneas.Std.WP.spec_mono (loop cp ops iter i d)
  intro out h
  exact ⟨ops.order _, fun t => by simpa [empty] using h t⟩

end RuleConstants.Source
