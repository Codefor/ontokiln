import Lean.Util.CollectAxioms
import Lean.Elab.Command
import crates.compiler.src.v4_materialize.RuleIRProof
import crates.compiler.src.v4_materialize.RuleNamesProof

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas

namespace RuleIR.Source

variable {K E D : Type} {eq : slot_plan.Equality E K} {vocab : rule_ir.Vocabulary D K}

def symbol : rule_ir.Token K → Option K
  | .Variable x => some x
  | _ => none

private theorem symbol_correct (t : rule_ir.Token K) :
    rule_plan.variable t = .ok (symbol t) := by cases t <;> rfl

private theorem zero : (0#usize).val = 0 := by decide

private theorem occurrences_correct (xs : Slice (rule_ir.Token K)) (before : alloc.vec.Vec K)
    (i : Usize) (room : before.val.length + (xs.val.drop i.val).length ≤ Usize.max) :
    rule_plan.slots_loop xs before i ⦃ r =>
      r.val = before.val ++ (xs.val.drop i.val).filterMap symbol ⦄ := by
  rw [rule_plan.slots_loop.eq_def]
  dsimp only
  split
  · have fits : i.val < xs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits] at room ⊢
    simp only [List.length_cons] at room
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec xs i fits)
    intro token ht
    rw [← ht, symbol_correct]
    simp only [Aeneas.Std.bind_ok, List.filterMap_cons]
    have record : (match symbol token with
        | none => Result.ok before
        | some k => alloc.vec.Vec.push before k) ⦃ next =>
          next.val = before.val ++ (symbol token).toList ∧
          next.val.length ≤ before.val.length + 1 ⦄ := by
      cases symbol token with
      | none => simp
      | some x =>
        apply Aeneas.Std.WP.spec_mono (alloc.vec.Vec.push_spec before x (by omega))
        intro next pushed
        simp [pushed]
    apply Aeneas.Std.WP.spec_bind record
    rintro next ⟨hnext, size⟩
    step as ⟨j, advanced⟩
    apply Aeneas.Std.WP.spec_mono (occurrences_correct xs next j (by rw [advanced]; omega))
    intro result reached
    rw [reached, hnext, advanced]
    cases symbol token <;> simp
  · have past : xs.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by xs.val.length - i.val
decreasing_by scalar_decr_tac

theorem slots_correct (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy K)
    (xs : Slice (rule_ir.Token K)) :
    rule_plan.slots cp eq xs ⦃ result =>
      result.val = SlotPlan.assign (xs.val.filterMap symbol) [] ∧
      result.val.Nodup ∧ ∀ k, k ∈ result.val ↔ rule_ir.Token.Variable k ∈ xs.val ⦄ := by
  unfold rule_plan.slots
  have empty : (alloc.vec.Vec.new K).val = [] := rfl
  apply Aeneas.Std.WP.spec_bind (occurrences_correct xs _ 0#usize (by simp [empty]))
  intro names read
  apply Aeneas.Std.WP.spec_mono (SlotPlan.allocate_correct same cp (alloc.vec.Vec.deref names))
  intro result allocated
  simp [alloc.vec.Vec.deref, read, empty] at allocated
  rw [allocated]
  obtain ⟨nd, keys⟩ := SlotPlan.allocation_set (xs.val.filterMap symbol) [] (by simp)
  refine ⟨rfl, nd, fun k => ?_⟩
  simp only [keys, List.not_mem_nil, false_or, List.mem_filterMap]
  constructor
  · rintro ⟨token, present, ident⟩
    cases token <;> simp [symbol] at ident
    subst k
    exact present
  · exact fun h => ⟨_, h, rfl⟩

open Classical in
private noncomputable def missing (slots : List K) (xs : List (rule_ir.Token K)) :=
  (xs.filterMap symbol).find? (fun k => decide (k ∉ slots))

private theorem missing_loop_correct (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy K)
    (slots : Slice K) (xs : Slice (rule_ir.Token K)) (i : Usize) :
    rule_plan.unbound_loop cp eq slots xs i ⦃ r =>
      r = missing slots.val (xs.val.drop i.val) ⦄ := by
  classical
  rw [rule_plan.unbound_loop.eq_def]
  dsimp only
  split
  · have fits : i.val < xs.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec xs i fits)
    intro token ht
    rw [← ht, symbol_correct]
    simp only [Aeneas.Std.bind_ok, missing, List.filterMap_cons]
    cases symbol token with
    | none =>
      step as ⟨j, advanced⟩
      apply Aeneas.Std.WP.spec_mono (missing_loop_correct same cp slots xs j)
      intro result h
      simpa only [advanced, missing] using h
    | some k =>
      apply Aeneas.Std.WP.spec_bind (SlotPlan.find_correct same cp slots k)
      intro hit search
      have absent := SlotPlan.absent _ _ _ search
      cases hit with
      | none => simp [core.option.Option.is_none, absent.mp rfl]
      | some n =>
        have yes : k ∈ slots.val := by by_contra no; cases absent.mpr no
        simp [core.option.Option.is_none, yes]
        step as ⟨j, advanced⟩
        apply Aeneas.Std.WP.spec_mono (missing_loop_correct same cp slots xs j)
        intro result h
        simpa [advanced, missing, yes] using h
  · have past : xs.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp [missing]
termination_by xs.val.length - i.val
decreasing_by all_goals scalar_decr_tac

open Classical in
theorem unbound_correct (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy K)
    (slots : Slice K) (xs : Slice (rule_ir.Token K)) :
    rule_plan.unbound cp eq slots xs ⦃ r =>
      r = (xs.val.filterMap symbol).find? (fun k => decide (k ∉ slots.val)) ⦄ := by
  simpa only [rule_plan.unbound, zero, List.drop_zero, missing] using
    missing_loop_correct same cp slots xs 0#usize

theorem resolve_correct (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy K)
    (slots : Slice K) (ident op iri resource literal : K) :
    rule_plan.resolve cp eq slots ident op iri resource literal ⦃ r =>
      match r with
      | .Err .Unbound => ident ∉ slots.val
      | .Err .Unsupported => ident ∈ slots.val ∧ RuleNames.FilterOf op iri resource literal none
      | .Ok (check, i) => SlotPlan.Lookup slots.val ident 0 (some i) ∧
          RuleNames.FilterOf op iri resource literal (some check) ⦄ := by
  unfold rule_plan.resolve
  apply Aeneas.Std.WP.spec_bind (SlotPlan.find_correct same cp slots ident)
  intro slot search
  have absent := SlotPlan.absent _ _ _ search
  cases slot with
  | none =>
    rw [Aeneas.Std.WP.spec_ok]
    exact absent.mp rfl
  | some i =>
    have yes : ident ∈ slots.val := by by_contra no; cases absent.mpr no
    apply Aeneas.Std.WP.spec_bind (RuleNames.filter_kind_correct same cp op iri resource literal)
    intro kind spec
    cases kind with
    | none => rw [Aeneas.Std.WP.spec_ok]; exact ⟨yes, spec⟩
    | some check => rw [Aeneas.Std.WP.spec_ok]; exact ⟨search, spec⟩

abbrev Input (K : Type) := Array (rule_ir.Token K) 4#usize
abbrev Output := Array binding.Cell 4#usize

def Encoded (slots : Slice K) (dict : K → Option U32) (d : U32)
    (x : Input K) (y : Option Output) :=
  AtomEncoding slots.val dict d x (y.map (·.val))

private theorem body_loop_correct (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy K)
    (terms : D) (dict : K → Option U32) (law : DictionaryLaw (vocab := vocab) terms dict)
    (slots : Slice K) (body : Slice (Input K)) (d : U32) (out : alloc.vec.Vec Output) (i : Usize)
    (room : out.val.length + (body.val.drop i.val).length ≤ Usize.max) :
    rule_plan.encode_body_loop cp eq vocab terms slots body d out i ⦃ r =>
      ∃ rest, Completed (Encoded slots dict d) (body.val.drop i.val) rest ∧
        r.map (·.val) = rest.map (out.val ++ ·) ⦄ := by
  rw [rule_plan.encode_body_loop.eq_def]
  dsimp only
  split
  · have fits : i.val < body.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits] at room ⊢
    simp only [List.length_cons] at room
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec body i fits)
    intro token ht
    rw [← ht]
    apply Aeneas.Std.WP.spec_bind (encode_atom_correct same cp terms dict law slots token d)
    intro atom h
    cases atom with
    | none =>
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨none, ⟨token, List.mem_cons_self, h⟩, rfl⟩
    | some a =>
      apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec out a (by omega))
      intro longer add
      step as ⟨j, advanced⟩
      apply Aeneas.Std.WP.spec_mono (body_loop_correct same cp terms dict law slots body d longer j (by
        rw [add, advanced]
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega))
      rintro answer ⟨suffix, done, ha⟩
      rw [advanced] at done
      cases suffix with
      | none =>
        obtain ⟨bad, present, failed⟩ := done
        exact ⟨none, ⟨bad, List.mem_cons_of_mem _ present, failed⟩, ha⟩
      | some tail =>
        exact ⟨some (a :: tail), Paired.cons h done, by simp [ha, add]⟩
  · have past : body.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past, Aeneas.Std.WP.spec_ok]
    exact ⟨some [], Paired.nil, by simp⟩
termination_by body.val.length - i.val
decreasing_by scalar_decr_tac

theorem lower_correct (same : SlotPlan.EqualityLaw eq) (cp : core.marker.Copy K)
    (terms : D) (dict : K → Option U32) (law : DictionaryLaw (vocab := vocab) terms dict)
    (slots : Slice K) (head : Input K) (body : Slice (Input K))
    (checks : alloc.vec.Vec (filters.Check × Usize)) (d : U32) :
    rule_plan.lower cp eq vocab terms slots head body checks d ⦃ r =>
      match r with
      | none => ∃ atom ∈ head :: body.val, Encoded slots dict d atom none
      | some prog =>
          Encoded slots dict d head (some prog.head) ∧
          Completed (Encoded slots dict d) body.val (some prog.body.val) ∧
          prog.filters = checks ∧ prog.variables.val = slots.val.length ⦄ := by
  unfold rule_plan.lower
  apply Aeneas.Std.WP.spec_bind (encode_atom_correct same cp terms dict law slots head d)
  intro encoded valid
  cases encoded with
  | none =>
    rw [Aeneas.Std.WP.spec_ok]
    exact ⟨head, List.mem_cons_self, valid⟩
  | some a =>
    have empty : (alloc.vec.Vec.new Output).val = [] := rfl
    apply Aeneas.Std.WP.spec_bind (body_loop_correct same cp terms dict law slots body d _ 0#usize
      (by simp [empty]))
    rintro answer ⟨suffix, rows, ha⟩
    rw [zero, List.drop_zero] at rows
    rw [empty] at ha
    cases answer with
    | none =>
      rw [Aeneas.Std.WP.spec_ok]
      cases suffix with
      | some ys => simp at ha
      | none =>
        obtain ⟨bad, present, failed⟩ := rows
        exact ⟨bad, List.mem_cons_of_mem _ present, failed⟩
    | some out =>
      rw [Aeneas.Std.WP.spec_ok]
      cases suffix with
      | none => simp at ha
      | some ys =>
        simp at ha
        subst ys
        exact ⟨valid, rows, rfl, by simp [Slice.len]⟩

open Lean in
run_cmd do
  for n in [``slots_correct, ``unbound_correct, ``resolve_correct, ``lower_correct,
            ``completed_length] do
    for dep in ← Lean.collectAxioms n do
      unless dep ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {dep}"

end RuleIR.Source
