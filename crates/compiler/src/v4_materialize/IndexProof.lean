import crates.compiler.src.v4_materialize.BindingProof
import crates.compiler.src.v4_materialize.BucketKeyProof
import src.engine.Cost

/-! K8. Compute the exact union of secondary keys selected at rule-body
positions. A variable is present iff an earlier atom binds its slot.
Plan construction uses the extracted selector, just as the runtime does. -/

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RuleBinding.Source (Atom atCell)
open index_plan (Plan)

namespace RuleIndex

private theorem zero : (0#usize).val = 0 := by decide

private theorem same_slot_correct (c : binding.Cell) (slot : Usize) :
    rule_contract.same_slot c slot ⦃ r => r = true ↔ c = .Var slot ⦄ := by
  cases c <;> simp [rule_contract.same_slot]

private theorem binds_atom_loop_correct (atom : Atom) (slot : Usize) (i : Usize) :
    rule_contract.binds_atom_loop atom slot i ⦃ r =>
      r = true ↔ ∃ x ∈ atom.val.drop i.val, x = .Var slot ⦄ := by
  rw [rule_contract.binds_atom_loop.eq_def]
  split
  · rename_i more
    have fits : i.val < atom.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons fits]
    apply Aeneas.Std.WP.spec_bind (Aeneas.Std.Array.index_usize_spec atom i (by simpa using fits))
    intro x atIndex
    rw [← atIndex]
    apply Aeneas.Std.WP.spec_bind (same_slot_correct x slot)
    intro valid hx
    cases valid with
    | true =>
      change (Result.ok true) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact ⟨fun _ => ⟨x, List.mem_cons_self, hx.mp rfl⟩, fun _ => rfl⟩
    | false =>
      have no : ¬ (x = .Var slot) := fun yes => Bool.false_ne_true (hx.mpr yes)
      change (do
        let next ← i + 1#usize
        rule_contract.binds_atom_loop atom slot next) ⦃ _ ⦄
      step as ⟨next, eq⟩
      apply Aeneas.Std.WP.spec_mono (binds_atom_loop_correct atom slot next)
      intro r result
      rw [eq] at result
      simp only [List.mem_cons] at *
      by_cases same : x = .Var slot
      · exact (no same).elim
      · cases r <;> simp_all [eq_comm]
  · rename_i done
    have past : atom.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le past]
    simp
termination_by atom.val.length - i.val
decreasing_by scalar_decr_tac

theorem binds_atom_correct (atom : Atom) (slot : Usize) :
    rule_contract.binds_atom atom slot ⦃ r => r = true ↔ binding.Cell.Var slot ∈ atom.val ⦄ := by
  simpa [rule_contract.binds_atom, zero, eq_comm] using binds_atom_loop_correct atom slot 0#usize

open Classical in
noncomputable def bound (prior : List Atom) : binding.Cell → Bool
  | .Fixed _ => true
  | .Var slot => decide (∃ a ∈ prior, binding.Cell.Var slot ∈ a.val)

noncomputable def keys (prior : List Atom) (a : Atom) : Cost.BoundKeys :=
  ⟨bound prior (atCell a 1), bound prior (atCell a 2), bound prior (atCell a 3)⟩

noncomputable def suffixKeys (body : List Atom) (i : Nat) :=
  ((body.drop i).zipIdx i).map fun (a, j) => keys (body.take j) a

noncomputable def inputs (program : List Program) :=
  program.flatMap fun r => suffixKeys r.body.val 0

def has (plan : Plan) : Cost.ExtraIndex → Bool
  | .subject => plan.subject
  | .subjectPredicate => plan.sp
  | .predicateObject => plan.po

def Extends (plan : Plan) (patterns : List Cost.BoundKeys) (result : Plan) : Prop :=
  ∀ k, has result k = (has plan k || Cost.needed patterns k)

private theorem marker_loop (body : Slice Atom) (limit slot i : Usize)
    (fits : limit.val ≤ body.val.length) :
    index_plan.marker_loop body limit slot i ⦃ value =>
      value.isSome = true ↔ ∃ a ∈ (body.val.take limit.val).drop i.val, binding.Cell.Var slot ∈ a.val ⦄ := by
  rw [index_plan.marker_loop.eq_def]
  split
  · rename_i more
    have hi : i.val < body.val.length := by scalar_tac
    have valid : i.val < (body.val.take limit.val).length := by
      rw [List.length_take]; scalar_tac
    rw [List.drop_eq_getElem_cons valid, List.getElem_take]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec body i hi)
    intro a ha
    rw [← ha]
    apply Aeneas.Std.WP.spec_bind (binds_atom_correct a slot)
    intro yes spec
    cases yes with
    | true =>
      simp only [ite_true, Aeneas.Std.WP.spec_ok]
      exact ⟨fun _ => ⟨a, List.mem_cons_self, spec.mp rfl⟩, fun _ => rfl⟩
    | false =>
      have no := mt spec.mpr Bool.false_ne_true
      simp only [Bool.false_eq_true, ite_false]
      step as ⟨j, next⟩
      apply Aeneas.Std.WP.spec_mono (marker_loop body limit slot j fits)
      intro v ih
      rw [next] at ih
      simpa [List.mem_cons, or_and_right, exists_or, no] using ih
  · have past : (body.val.take limit.val).length ≤ i.val := by
      rw [List.length_take]; scalar_tac
    simp [List.drop_of_length_le past]
termination_by limit.val - i.val
decreasing_by scalar_decr_tac

theorem marker_correct (body : Slice Atom) (i : Usize) (c : binding.Cell)
    (fits : i.val ≤ body.val.length) :
    index_plan.marker body i c ⦃ value => value.isSome = bound (body.val.take i.val) c ⦄ := by
  classical
  cases c with
  | Fixed => simp [index_plan.marker, bound]
  | Var slot =>
    apply Aeneas.Std.WP.spec_mono (marker_loop body i slot 0#usize fits)
    intro v h
    apply Bool.eq_iff_iff.mpr
    simpa [bound, zero] using h

private theorem include_correct (plan : Plan) (s p o : Option U32) :
    (do let k ← bucket_key.choose s p o
        index_plan.Plan.include plan k) ⦃ next =>
      Extends plan [⟨s.isSome, p.isSome, o.isSome⟩] next ⦄ := by
  cases s <;> cases p <;> cases o <;>
    simp only [bucket_key.choose, Aeneas.Std.bind_ok, index_plan.Plan.include,
      Aeneas.Std.WP.spec_ok, Extends] <;>
    intro k <;> cases k <;> simp [Cost.needed, Cost.demand, has]

private theorem cell (a : Atom) (i : Usize) (fits : i.val < 4) :
    Aeneas.Std.Array.index_usize a i = .ok (atCell a i.val) := by
  have hi : i.val < a.val.length := by simpa using fits
  simp [Aeneas.Std.Array.index_usize, atCell, List.getElem?_eq_getElem hi]

private theorem body_loop (plan : Plan) (body : Slice Atom) (i : Usize) :
    index_plan.add_body_loop plan body i ⦃ next => Extends plan (suffixKeys body.val i.val) next ⦄ := by
  rw [index_plan.add_body_loop.eq_def]
  dsimp only
  split
  · have hi : i.val < body.val.length := by scalar_tac
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec body i hi)
    intro a ha
    simp only [cell _ _ (by decide : (1#usize).val < 4), cell _ _ (by decide : (2#usize).val < 4),
      cell _ _ (by decide : (3#usize).val < 4), Aeneas.Std.bind_ok]
    apply Aeneas.Std.WP.spec_bind (marker_correct body i _ hi.le)
    intro s hs
    apply Aeneas.Std.WP.spec_bind (marker_correct body i _ hi.le)
    intro p hp
    apply Aeneas.Std.WP.spec_bind (marker_correct body i _ hi.le)
    intro o ho
    rw [← Aeneas.Std.bind_assoc]
    apply Aeneas.Std.WP.spec_bind (include_correct plan s p o)
    intro mid hm
    rw [hs, hp, ho] at hm
    step as ⟨j, next⟩
    apply Aeneas.Std.WP.spec_mono (body_loop mid body j)
    intro out more k
    rw [more, hm, next]
    simp only [suffixKeys, List.drop_eq_getElem_cons hi, ← ha, List.zipIdx_cons, List.map_cons,
      Cost.needed, List.any_cons, List.any_nil, Bool.or_false, Bool.or_assoc, keys]
    rfl
  · have past : body.val.length ≤ i.val := by scalar_tac
    simp [Extends, suffixKeys, List.drop_of_length_le past, Cost.needed]
termination_by body.val.length - i.val
decreasing_by scalar_decr_tac

private theorem program_loop (program : Slice Program) (plan : Plan) (i : Usize) :
    index_plan.for_program_loop program plan i ⦃ next =>
      Extends plan (inputs (program.val.drop i.val)) next ⦄ := by
  rw [index_plan.for_program_loop.eq_def]
  dsimp only
  split
  · have hi : i.val < program.val.length := by scalar_tac
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec program i hi)
    intro rule atRule
    apply Aeneas.Std.WP.spec_bind (body_loop plan (alloc.vec.Vec.deref rule.body) 0#usize)
    intro mid first
    step as ⟨j, next⟩
    apply Aeneas.Std.WP.spec_mono (program_loop program mid j)
    intro out more k
    rw [more, first, next, List.drop_eq_getElem_cons hi, ← atRule]
    simp [inputs, Cost.needed, Bool.or_assoc, alloc.vec.Vec.deref]
  · have past : program.val.length ≤ i.val := by scalar_tac
    simp [Extends, inputs, List.drop_of_length_le past, Cost.needed]
termination_by program.val.length - i.val
decreasing_by scalar_decr_tac

theorem plan_exact (program : Slice Program) :
    index_plan.for_program program ⦃ plan =>
      ∀ k, has plan k = Cost.needed (inputs program.val) k ⦄ := by
  apply Aeneas.Std.WP.spec_mono (program_loop program ⟨false,false,false⟩ 0#usize)
  intro plan spec k
  rw [spec, zero, List.drop_zero]
  cases k <;> rfl

def width (plan : Plan) : Nat :=
  1 + plan.subject.toNat + plan.sp.toNat + plan.po.toNat

theorem index_cost (program : Slice Program) (seed inferred delta word : Nat)
    (live : delta ≤ inferred) :
    index_plan.for_program program ⦃ plan =>
      let shapes := inputs program.val
      let n := seed + 2 * inferred
      width plan * n = Cost.indexWrites shapes seed inferred ∧
      Cost.indexPayload shapes word (seed + inferred) delta ≤ word * (width plan * n) ∧
      width plan * n ≤ 4 * n ⦄ := by
  apply Aeneas.Std.WP.spec_mono (plan_exact program)
  intro plan spec
  have same : Cost.postings (inputs program.val) = width plan := by
    unfold Cost.postings
    rw [← spec, ← spec, ← spec]
    rfl
  have cap : width plan ≤ 4 := by
    unfold width
    cases plan.subject <;> cases plan.sp <;> cases plan.po <;> decide
  dsimp only [Cost.indexWrites, Cost.indexPayload]
  rw [same]
  exact ⟨rfl, Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega)), Nat.mul_le_mul_right _ cap⟩

/-- Any binding pattern represented by the compiled plan uses the requested
key directly, including the all-rows case. No fallback is needed. -/
theorem planned_lookup (program : Slice Program) (s p o : Option U32)
    (present : (⟨s.isSome, p.isSome, o.isSome⟩ : Cost.BoundKeys) ∈ inputs program.val) :
    (do let plan ← index_plan.for_program program
        let k ← bucket_key.choose s p o
        let selected ← plan.available k
        Result.ok (k, selected)) ⦃ r => r.2 = r.1 ⦄ := by
  apply Aeneas.Std.WP.spec_bind (plan_exact program)
  intro plan spec
  have requested (k) (h : Cost.demand ⟨s.isSome,p.isSome,o.isSome⟩ = some k) :
      has plan k = true := by
    rw [spec, Cost.needed, List.any_eq_true]
    exact ⟨_, present, by simp [h]⟩
  cases s <;> cases p <;> cases o <;>
    simp [bucket_key.choose, index_plan.Plan.available] <;>
    first | (have he : plan.subject = true := requested .subject rfl; simp [he]) |
      (have he : plan.sp = true := requested .subjectPredicate rfl; simp [he]) |
      (have he : plan.po = true := requested .predicateObject rfl; simp [he])

end RuleIndex
