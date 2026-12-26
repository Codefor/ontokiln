import crates.compiler.src.v4_materialize.PivotProof

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open scoped Aeneas
open RuleJoin (Emitted Reaches ProgramValid OutputContract)
open RuleBinding.Source (Quad Slots)
open RuleRelation (Pair StoreContract WellIndexed)

namespace RuleRound

def initialSlots (r : Program) : Slots :=
  Slice.from (List.replicate r.variables.val none) (by simp only [List.length_replicate]; scalar_tac)

open RuleBinding.Source in
private theorem binds_slots {s t : Slots} {a : Atom} {q : Quad}
    (step : RuleJoin.Binds s t a q) (slot : Usize) :
    (envOf t slot).isSome = true ↔
      (envOf s slot).isSome = true ∨ binding.Cell.Var slot ∈ a.val := by
  have columns : (coordinates a q).map Prod.fst = a.val.map decode :=
    List.map_fst_zip (by simp)
  simp only [Option.isSome_iff_exists]
  constructor
  · rintro ⟨x, hx⟩
    rcases step.2.2.2 _ _ hx with old | fresh
    · exact .inl ⟨_, old⟩
    · have mem : RuleBinding.Cell.var slot ∈ (coordinates a q).map Prod.fst :=
        List.mem_map.mpr ⟨_, fresh, rfl⟩
      rw [columns] at mem
      obtain ⟨c, hc, eq⟩ := List.mem_map.mp mem
      cases c <;> simp [decode] at eq
      exact .inr (eq ▸ hc)
  · rintro (⟨x, hx⟩ | mem)
    · exact ⟨x, step.2.1 _ _ hx⟩
    · have seen : RuleBinding.Cell.var slot ∈ (coordinates a q).map Prod.fst := by
        rw [columns]
        exact List.mem_map.mpr ⟨_, mem, rfl⟩
      obtain ⟨⟨c,x⟩, present, rfl⟩ := List.mem_map.mp seen
      exact ⟨x, step.2.2.1 _ present⟩

open RuleBinding.Source in
private theorem prefix_slots {domain : RuleJoin.Domain} {prior : List Atom} {i : Nat} {s t : Slots}
    (reached : Reaches domain prior i s t) (slot : Usize) :
    (envOf t slot).isSome = true ↔ (envOf s slot).isSome = true ∨
      ∃ a ∈ prior, binding.Cell.Var slot ∈ a.val := by
  induction prior generalizing i s with
  | nil =>
    change t = s at reached
    simp [reached]
  | cons a rest ih =>
    obtain ⟨_, _, mid, step, tail⟩ := reached
    rw [ih tail, binds_slots step]
    simp [or_and_right, exists_or, or_assoc]

open RuleBinding.Source in
/-- For any successful prefix, even with a different pivot domain at each
position, the production atom pattern selects a key included by the plan. -/
theorem reachable_lookup (program : Slice Program) (r : Program) (member : r ∈ program.val)
    (prior : List Atom) (a : Atom) (tail : List Atom) (pos : r.body.val = prior ++ a :: tail)
    (domain : RuleJoin.Domain) (env : Slots) (reached : Reaches domain prior 0 (initialSlots r) env)
    (valid : Valid a env) :
    (do let pat ← binding.atom_pattern a env
        let plan ← index_plan.for_program program
        let k ← bucket_key.choose (atBinding pat 1) (atBinding pat 2) (atBinding pat 3)
        let selected ← plan.available k
        Result.ok (k, selected)) ⦃ out => out.2 = out.1 ⦄ := by
  classical
  have shape (c : binding.Cell) : (valueOf env c).isSome = RuleIndex.bound prior c := by
    cases c with
    | Fixed => rfl
    | Var slot =>
      apply Bool.eq_iff_iff.mpr
      have empty : envOf (initialSlots r) slot = none := by
        rw [envOf, initialSlots, Slice.from_val, List.getElem?_replicate]
        split <;> rfl
      simpa [valueOf, decode, RuleIndex.bound, empty] using prefix_slots reached slot
  apply Aeneas.Std.WP.spec_bind (atom_pattern_correct a env valid)
  intro pat hp
  apply RuleIndex.planned_lookup
  have key : RuleIndex.keys prior a ∈ RuleIndex.inputs program.val := by
    apply List.mem_flatMap.mpr
    refine ⟨r, member, ?_⟩
    simp only [RuleIndex.suffixKeys, List.drop_zero, pos]
    apply List.mem_map.mpr
    refine ⟨(a, prior.length), List.mk_mem_zipIdx_iff_getElem?.mpr ?_, ?_⟩
    · simp
    · simp
  rw [show atBinding pat 1 = valueOf env (atCell a 1) from hp 1,
      show atBinding pat 2 = valueOf env (atCell a 2) from hp 2,
      show atBinding pat 3 = valueOf env (atCell a 3) from hp 3, shape, shape, shape]
  exact key

def ValidRule (r : Program) : Prop :=
  r.body.val ≠ [] ∧ ProgramValid r.head r.body.val r.filters.val (initialSlots r)

/-- Mathematical round, in terms of possible groundings of any rule, with
at least one premise in delta. Does not refer to rule or pivot iteration. -/
def ReadyDelta (program : List Program) (kinds : Slice U8) (all delta : List Quad) (q : Quad) : Prop :=
  ∃ r ∈ program, Emitted r.head r.filters.val kinds
    (RulePivots.DeltaTouched all delta r.body.val (initialSlots r)) q

def Ready (program : List Program) (kinds : Slice U8) (known : List Quad) (q : Quad) : Prop :=
  ∃ r ∈ program, Emitted r.head r.filters.val kinds
    (Reaches (fun _ => known) r.body.val 0 (initialSlots r)) q

def RejectedDelta (program : List Program) (kinds : Slice U8) (all delta : List Quad)
    (status : join.Status) : Prop :=
  ∃ r ∈ program, RuleJoin.Failed r.head r.filters.val kinds
    (RulePivots.DeltaTouched all delta r.body.val (initialSlots r)) status

def Rejected (program : List Program) (kinds : Slice U8) (all : List Quad)
    (status : join.Status) : Prop :=
  ∃ r ∈ program, RuleJoin.Failed r.head r.filters.val kinds
    (Reaches (fun _ => all) r.body.val 0 (initialSlots r)) status

private theorem changeUniverse {xs ys : List Quad} (inc : xs ⊆ ys)
    (atoms : List RuleBinding.Source.Atom) (env final : Slots) (i j : Nat)
    (reaches : Reaches (fun _ => xs) atoms i env final) :
    Reaches (fun _ => ys) atoms j env final := by
  induction atoms generalizing env i j with
  | nil => exact reaches
  | cons a rest ih =>
    obtain ⟨q, present, mid, binds, tail⟩ := reaches
    exact ⟨q, inc present, mid, binds, ih _ _ _ tail⟩

private theorem touched_reaches {all delta : List Quad}
    (atoms : List RuleBinding.Source.Atom) (env final : Slots) (i : Nat)
    (touches : RulePivots.DeltaTouched all delta atoms env final) :
    Reaches (fun _ => all) atoms i env final := by
  induction atoms generalizing env i with
  | nil => exact touches.elim
  | cons a rest ih =>
    rcases touches with ⟨q, mem, _, mid, binds, tail⟩ | ⟨q, mem, mid, binds, tail⟩
    · exact ⟨q, mem, mid, binds, changeUniverse (fun _ => id) _ _ _ _ _ tail⟩
    · exact ⟨q, mem, mid, binds, ih _ _ tail⟩

private theorem classify {previous all delta : List Quad}
    (new : ∀ q, q ∈ all → q ∉ previous → q ∈ delta)
    (atoms : List RuleBinding.Source.Atom) (env final : Slots) (i : Nat)
    (reaches : Reaches (fun _ => all) atoms i env final) :
    Reaches (fun _ => previous) atoms i env final ∨
      RulePivots.DeltaTouched all delta atoms env final := by
  classical
  induction atoms generalizing env i with
  | nil => exact .inl reaches
  | cons a rest ih =>
    obtain ⟨q, present, mid, binds, tail⟩ := reaches
    by_cases old : q ∈ previous
    · rcases ih _ _ tail with oldTail | newTail
      · exact .inl ⟨q, old, mid, binds, oldTail⟩
      · exact .inr (.inr ⟨q, present, mid, binds, newTail⟩)
    · exact .inr (.inl ⟨q, present, new q present old, mid, binds,
        changeUniverse (fun _ => id) _ _ _ _ _ tail⟩)

theorem ready_mono {p : List Program} {kinds : Slice U8} {xs ys : List Quad}
    (inc : xs ⊆ ys) {q : Quad} (derivation : Ready p kinds xs q) : Ready p kinds ys q := by
  obtain ⟨r, hr, final, reaches, emit⟩ := derivation
  exact ⟨r, hr, final, changeUniverse inc _ _ _ _ _ reaches, emit⟩

theorem delta_is_ready {p : List Program} {kinds : Slice U8} {all delta : List Quad}
    {q : Quad} (derived : ReadyDelta p kinds all delta q) : Ready p kinds all q := by
  obtain ⟨r, hr, final, touches, emit⟩ := derived
  exact ⟨r, hr, final, touched_reaches _ _ _ _ touches, emit⟩

theorem delta_failure_is_reachable {p : List Program} {kinds : Slice U8} {all delta : List Quad}
    {status : join.Status} (failure : RejectedDelta p kinds all delta status) :
    Rejected p kinds all status := by
  obtain ⟨r, mr, final, d, touched, finished, eq⟩ := failure
  exact ⟨r, mr, final, d, touched_reaches _ _ _ _ touched, finished, eq⟩

theorem rejection_mono {p : List Program} {kinds : Slice U8} {all superset : List Quad}
    (inc : all ⊆ superset) {status : join.Status} (failure : Rejected p kinds all status) :
    Rejected p kinds superset status := by
  obtain ⟨r, mr, final, d, reaches, finished, eq⟩ := failure
  exact ⟨r, mr, final, d, changeUniverse inc _ _ _ _ _ reaches, finished, eq⟩

theorem ready_is_old_or_delta {p : List Program} {kinds : Slice U8} {previous all delta : List Quad}
    (new : ∀ q, q ∈ all → q ∉ previous → q ∈ delta)
    {q : Quad} (derivation : Ready p kinds all q) :
    Ready p kinds previous q ∨ ReadyDelta p kinds all delta q := by
  obtain ⟨r, hr, final, reaches, emit⟩ := derivation
  rcases classify new _ _ _ _ reaches with old | fresh
  · exact .inl ⟨r, hr, final, old, emit⟩
  · exact .inr ⟨r, hr, final, fresh, emit⟩

def Clean (p : List Program) (kinds : Slice U8) (rows : List Quad) : Prop :=
  ∀ e, e ≠ .Done → ¬ Rejected p kinds rows e

theorem clean_mono {p : List Program} {kinds : Slice U8} {xs ys : List Quad}
    (inc : xs ⊆ ys) (safe : Clean p kinds ys) : Clean p kinds xs :=
  fun e ne bad => safe e ne (rejection_mono inc bad)

theorem rejected_is_old_or_delta {p : List Program} {kinds : Slice U8}
    {previous all delta : List Quad} (new : ∀ q, q ∈ all → q ∉ previous → q ∈ delta)
    {e : join.Status} (bad : Rejected p kinds all e) :
    Rejected p kinds previous e ∨ RejectedDelta p kinds all delta e := by
  obtain ⟨r, hr, final, d, reaches, done, eq⟩ := bad
  rcases classify new _ _ _ _ reaches with old | fresh
  · exact .inl ⟨r, hr, final, d, old, done, eq⟩
  · exact .inr ⟨r, hr, final, d, fresh, done, eq⟩

theorem empty_clean {p : List Program} {kinds : Slice U8}
    (valid : ∀ r ∈ p, ValidRule r) : Clean p kinds [] := by
  rintro _ _ ⟨r, hr, _, _, reaches, _⟩
  obtain ⟨a, rest, body⟩ := List.exists_cons_of_ne_nil (valid r hr).1
  rw [body] at reaches
  obtain ⟨row, h, _⟩ := reaches
  exact List.not_mem_nil h

theorem empty_seed_cannot_fire {p : List Program} {kinds : Slice U8}
    (valid : ∀ r ∈ p, ValidRule r) (q : Quad) : ¬ Ready p kinds [] q := by
  rintro ⟨r, hr, final, reaches, _⟩
  obtain ⟨a, rest, body⟩ := List.exists_cons_of_ne_nil (valid r hr).1
  rw [body] at reaches
  obtain ⟨row, h, _⟩ := reaches
  exact List.not_mem_nil h

variable {S P F : Type} {m : relation.BucketStore S U32} {n : relation.BucketStore P Pair}
  {one : S → U32 → List Nat} {two : P → Pair → List Nat}
  {writer : join.Output F} {contains : F → Quad → Prop}

private theorem empty_slots_loop_correct (count i : Usize) (acc : alloc.vec.Vec (Option U32))
    (length : acc.val.length = i.val) :
    saturation.empty_slots_loop count acc i ⦃ slots =>
      slots.val = acc.val ++ List.replicate (count.val - i.val) none ⦄ := by
  rw [saturation.empty_slots_loop.eq_def]
  split
  · rename_i more
    have enough : i.val < count.val := by scalar_tac
    apply Aeneas.Std.WP.spec_bind (alloc.vec.Vec.push_spec acc none (by scalar_tac))
    intro extended pushed
    step as ⟨j, next⟩
    apply Aeneas.Std.WP.spec_mono
      (empty_slots_loop_correct count j extended (by simp [pushed, length, next]))
    intro result eq
    have gap : count.val - i.val = 1 + (count.val - j.val) := by omega
    simpa [gap, List.replicate_add, pushed, List.append_assoc] using eq
  · rename_i done
    have gap : count.val - i.val = 0 := by scalar_tac
    simp [gap]
termination_by count.val - i.val
decreasing_by scalar_decr_tac

private theorem empty_slots_correct (count : Usize) :
    saturation.empty_slots count ⦃ slots => slots.val = List.replicate count.val none ⦄ := by
  unfold saturation.empty_slots
  have zero : (0#usize).val = 0 := by decide
  apply Aeneas.Std.WP.spec_mono (empty_slots_loop_correct count 0#usize _ (by rfl))
  intro slots eq
  change slots.val = [] ++ List.replicate (count.val - (0#usize).val) none at eq
  simpa [zero] using eq

private theorem round_loop_correct
    (single : StoreContract m one) (pair : StoreContract n two)
    (out : OutputContract writer contains) (program : Slice Program)
    (all delta : relation.IndexedRelation S P) (kinds : Slice U8) (before : F)
    (allValid : RuleRelation.Readable one two all) (deltaValid : RuleRelation.Readable one two delta)
    (inc : delta.rows.val ⊆ all.rows.val)
    (valid : ∀ r ∈ program.val, ValidRule r)
    (evaluations i : Usize) :
    saturation.round_loop m n writer program all delta kinds before evaluations i ⦃ result =>
      (result.1 = .Done → ∀ q, contains result.2.1 q ↔ contains before q ∨
        ReadyDelta (program.val.drop i.val) kinds all.rows.val delta.rows.val q) ∧
      (result.1 ≠ .Done → RejectedDelta (program.val.drop i.val) kinds all.rows.val delta.rows.val result.1) ∧
      (result.1 = .Done → ∀ e, e ≠ .Done → ¬ RejectedDelta (program.val.drop i.val) kinds all.rows.val delta.rows.val e) ⦄ := by
  rw [saturation.round_loop.eq_def]
  dsimp only
  split
  · rename_i more
    have fits : i.val < program.val.length := by scalar_tac
    have equation := List.drop_eq_getElem_cons fits
    rw [equation]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec program i fits)
    intro r hr
    have rOk := valid r (hr ▸ List.getElem_mem fits)
    apply Aeneas.Std.WP.spec_bind (empty_slots_correct r.variables)
    intro env replicated
    simp only [lift, alloc.vec.Vec.deref_mut, Aeneas.Std.bind_ok]
    have same : env.slice = initialSlots r := by
      apply (Slice.eq_iff _ _).mpr
      rw [initialSlots, Slice.from_val]
      exact replicated
    have checked := RulePivots.all_pivots_readable single pair out r.head
      (alloc.vec.Vec.deref r.body) (alloc.vec.Vec.deref r.filters) (initialSlots r)
      all delta kinds before allValid deltaValid
      (by simpa [alloc.vec.Vec.deref] using rOk.2) inc
    rw [← same] at checked
    change (Aeneas.Std.bind (join.all_pivots m n writer r.head
      (alloc.vec.Vec.deref r.body) (alloc.vec.Vec.deref r.filters) env.slice all delta kinds before) _) ⦃ _ ⦄
    apply Aeneas.Std.WP.spec_bind checked
    rintro ⟨status, restored, output⟩ ⟨_, effect⟩
    have emit (q : Quad) (ok : status = .Done) :
        contains output q ↔ contains before q ∨
          Emitted r.head r.filters.val kinds (RulePivots.DeltaTouched all.rows.val
            delta.rows.val r.body.val (initialSlots r)) q := by
      simpa only [same, alloc.vec.Vec.deref, Slice.from_val] using effect.output_iff ok q
    have badRule (no : status ≠ .Done) :
        RejectedDelta (program.val[i.val] :: program.val.drop (i.val + 1))
          kinds all.rows.val delta.rows.val status := by
      have witness := effect.error no
      rw [← hr]
      exact ⟨r, List.mem_cons_self, by
        simpa only [same, alloc.vec.Vec.deref, Slice.from_val] using witness⟩
    cases status with
    | Done =>
      step as ⟨j, advanced⟩
      apply Aeneas.Std.WP.spec_mono
        (round_loop_correct single pair out program all delta kinds output
          allValid deltaValid inc valid _ j)
      rintro ⟨status, state, stats⟩ ⟨post, fault, clean⟩
      refine ⟨?_, ?_, ?_⟩
      · intro ok q
        have h := post ok q
        rw [advanced, emit q rfl] at h
        rw [← hr]
        have sep :
            ReadyDelta (r :: program.val.drop (i.val + 1)) kinds all.rows.val delta.rows.val q ↔
              Emitted r.head r.filters.val kinds (RulePivots.DeltaTouched all.rows.val
                delta.rows.val r.body.val (initialSlots r)) q ∨
              ReadyDelta (program.val.drop (i.val + 1)) kinds all.rows.val delta.rows.val q := by
          constructor
          · rintro ⟨rule, belongs, derived⟩
            rcases List.mem_cons.mp belongs with rfl | present
            · exact .inl derived
            · exact .inr ⟨rule, present, derived⟩
          · rintro (current | ⟨rule, belongs, derived⟩)
            · exact ⟨r, List.mem_cons_self, current⟩
            · exact ⟨rule, List.mem_cons_of_mem _ belongs, derived⟩
        rw [sep, ← or_assoc]
        exact h
      · intro failure
        obtain ⟨rule, belongs, witness⟩ := fault failure
        rw [advanced] at belongs
        exact ⟨rule, List.mem_cons_of_mem _ belongs, witness⟩
      · rintro success e ne ⟨rule, belongs, witness⟩
        rw [← hr] at belongs
        rcases List.mem_cons.mp belongs with rfl | rest
        · apply effect.noError rfl e ne
          simpa only [same, alloc.vec.Vec.deref, Slice.from_val] using witness
        · apply clean success e ne
          rw [advanced]
          exact ⟨rule, rest, witness⟩
    | UnboundFilter | UnboundHead | DefaultInTerm | InvalidKind =>
      exact (Aeneas.Std.WP.spec_ok _).mpr ⟨(fun eq => by cases eq), badRule, fun eq => by cases eq⟩
  · rename_i past
    have done : program.val.length ≤ i.val := by scalar_tac
    rw [List.drop_of_length_le done]
    simp [ReadyDelta, RejectedDelta]
termination_by program.val.length - i.val
decreasing_by scalar_decr_tac

theorem round_readable
    (single : StoreContract m one) (pair : StoreContract n two)
    (out : OutputContract writer contains) (program : Slice Program)
    (all delta : relation.IndexedRelation S P) (kinds : Slice U8) (before : F)
    (allValid : RuleRelation.Readable one two all) (deltaValid : RuleRelation.Readable one two delta)
    (inc : delta.rows.val ⊆ all.rows.val) (valid : ∀ r ∈ program.val, ValidRule r)
    (evaluations : Usize) :
    saturation.round m n writer program all delta kinds before evaluations ⦃ result =>
      (result.1 = .Done → ∀ q, contains result.2.1 q ↔ contains before q ∨
        ReadyDelta program.val kinds all.rows.val delta.rows.val q) ∧
      (result.1 ≠ .Done → RejectedDelta program.val kinds all.rows.val delta.rows.val result.1) ∧
      (result.1 = .Done → ∀ e, e ≠ .Done → ¬ RejectedDelta program.val kinds all.rows.val delta.rows.val e) ⦄ := by
  have zero : (0#usize).val = 0 := by decide
  simpa only [saturation.round, zero, List.drop_zero] using
    round_loop_correct single pair out program all delta kinds before allValid deltaValid inc valid evaluations 0#usize

theorem round_checked
    (single : StoreContract m one) (pair : StoreContract n two)
    (out : OutputContract writer contains) (program : Slice Program)
    (all delta : relation.IndexedRelation S P) (kinds : Slice U8) (before : F)
    (allValid : WellIndexed one two all) (deltaValid : WellIndexed one two delta)
    (inc : delta.rows.val ⊆ all.rows.val) (valid : ∀ r ∈ program.val, ValidRule r)
    (evaluations : Usize) :
    saturation.round m n writer program all delta kinds before evaluations ⦃ result =>
      (result.1 = .Done → ∀ q, contains result.2.1 q ↔ contains before q ∨
        ReadyDelta program.val kinds all.rows.val delta.rows.val q) ∧
      (result.1 ≠ .Done → RejectedDelta program.val kinds all.rows.val delta.rows.val result.1) ∧
      (result.1 = .Done → ∀ e, e ≠ .Done → ¬ RejectedDelta program.val kinds all.rows.val delta.rows.val e) ⦄ := by
  exact round_readable single pair out program all delta kinds before
    (allValid.for_plan _) (deltaValid.for_plan _) inc valid evaluations

theorem round_correct
    (single : StoreContract m one) (pair : StoreContract n two)
    (out : OutputContract writer contains) (program : Slice Program)
    (all delta : relation.IndexedRelation S P) (kinds : Slice U8) (before : F)
    (allValid : WellIndexed one two all) (deltaValid : WellIndexed one two delta)
    (inc : delta.rows.val ⊆ all.rows.val) (valid : ∀ r ∈ program.val, ValidRule r)
    (evaluations : Usize) :
    saturation.round m n writer program all delta kinds before evaluations ⦃ result =>
      (result.1 = .Done → ∀ q, contains result.2.1 q ↔ contains before q ∨
        ReadyDelta program.val kinds all.rows.val delta.rows.val q) ∧
      (result.1 ≠ .Done → RejectedDelta program.val kinds all.rows.val delta.rows.val result.1) ⦄ := by
  apply Aeneas.Std.WP.spec_mono
    (round_checked single pair out program all delta kinds before allValid deltaValid inc valid evaluations)
  exact fun _ h => ⟨h.1, h.2.1⟩

/-- info: 'RuleRound.round_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms round_correct

end RuleRound
