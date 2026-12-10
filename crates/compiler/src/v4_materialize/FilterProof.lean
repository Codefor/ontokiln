import crates.compiler.src.v4_materialize.BindingProof
import crates.compiler.src.v4_materialize.filters

/-! Check the actual Rust rule-leaf filter loop against term-kind semantics. -/

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open RuleBinding.Source (Slots envOf)
open scoped Aeneas

namespace MaterializationFilters

abbrev Entry := filters.Check × Usize

def decode : filters.Check → Required
  | .Iri => .iri
  | .Resource => .resource
  | .Literal => .literal

def tagOf (kinds : Slice U8) (id : U32) : U8 := kinds.val[id.val]?.getD 68#u8

def Satisfied (env : Slots) (kinds : Slice U8) (entry : Entry) : Prop :=
  ∃ id, envOf env entry.2 = some id ∧ Holds (decode entry.1) (tagOf kinds id).val

/-- Outcome is determined by the first nonsatisfying filter, if any. -/
inductive Outcome (env : Slots) (kinds : Slice U8) :
    List Entry → filters.Decision → Prop
  | done : Outcome env kinds [] .Accept
  | unbound {f : Entry} {tail} (absent : envOf env f.2 = none) :
      Outcome env kinds (f :: tail) .Unbound
  | reject {f : Entry} {tail} {id}
      (present : envOf env f.2 = some id) (wrong : ¬ Holds (decode f.1) (tagOf kinds id).val) :
      Outcome env kinds (f :: tail) .Reject
  | pass {f : Entry} {tail} {out} (good : Satisfied env kinds f) (rest : Outcome env kinds tail out) :
      Outcome env kinds (f :: tail) out

theorem read_kind (kinds : Slice U8) (term : U32) :
    filters.kind_at kinds term ⦃ actual => actual = tagOf kinds term ⦄ := by
  unfold filters.kind_at
  apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .Usize term (by scalar_tac))
  intro id same
  dsimp only
  split
  · rename_i inside
    have h : id.val < kinds.val.length := by scalar_tac
    apply Aeneas.Std.WP.spec_mono (Slice.index_usize_spec kinds id h)
    intro val eq
    simp only [tagOf, ← same, List.getElem?_eq_getElem h, Option.getD_some]
    exact eq
  · rename_i outside
    have h : kinds.val.length ≤ id.val := by scalar_tac
    simp [tagOf, ← same, List.getElem?_eq_none h]

private theorem holds_correct (check : filters.Check) (tag : U8) :
    filters.holds check tag ⦃ ok => ok = true ↔ Holds (decode check) tag.val ⦄ := by
  cases check with
  | Iri => simp [filters.holds, decode, Holds, UScalar.eq_equiv]
  | Literal => simp [filters.holds, decode, Holds, UScalar.eq_equiv]
  | Resource =>
    by_cases h : tag.val = 73 <;> simp [filters.holds, decode, Holds, UScalar.eq_equiv, h]

private theorem evaluate_loop (fs : Slice Entry) (env : Slots) (kinds : Slice U8)
    (i : Usize) (valid : ∀ e ∈ fs.val, e.2.val < env.val.length) :
    filters.evaluate_loop fs env kinds i ⦃ result => Outcome env kinds (fs.val.drop i.val) result ⦄ := by
  rw [filters.evaluate_loop.eq_def]
  dsimp only
  split
  · rename_i inside
    have here : i.val < fs.val.length := by scalar_tac
    have splitAt := List.drop_eq_getElem_cons here
    rw [splitAt]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec fs i here)
    rintro ⟨check, slot⟩ atIndex
    have safe := valid (check, slot) (atIndex ▸ List.getElem_mem here)
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec env slot safe)
    intro found read
    have readBinding : envOf env slot = found := by
      simp [envOf, List.getElem?_eq_getElem safe, read]
    rw [← atIndex]
    cases found with
    | none =>
      change (Result.ok filters.Decision.Unbound) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      exact .unbound readBinding
    | some id =>
      apply Aeneas.Std.WP.spec_bind (read_kind kinds id)
      intro tag tagEq
      apply Aeneas.Std.WP.spec_bind (holds_correct check tag)
      intro accepts h
      rw [tagEq] at h
      cases accepts
      · change (Result.ok filters.Decision.Reject) ⦃ _ ⦄
        rw [Aeneas.Std.WP.spec_ok]
        exact .reject readBinding (fun yes => Bool.false_ne_true (h.mpr yes))
      · change (do
          let next ← i + 1#usize
          filters.evaluate_loop fs env kinds next) ⦃ _ ⦄
        step as ⟨next, nextEq⟩
        apply Aeneas.Std.WP.spec_mono (evaluate_loop fs env kinds next valid)
        intro future hFuture
        rw [nextEq] at hFuture
        exact .pass ⟨id, readBinding, h.mp rfl⟩ hFuture
  · rename_i past
    rw [Aeneas.Std.WP.spec_ok, List.drop_of_length_le (by scalar_tac)]
    exact .done
termination_by fs.val.length - i.val
decreasing_by scalar_decr_tac

theorem evaluates_first_failure (fs : Slice Entry) (env : Slots) (kinds : Slice U8)
    (valid : ∀ e ∈ fs.val, e.2.val < env.val.length) :
    filters.evaluate fs env kinds ⦃ result => Outcome env kinds fs.val result ⦄ := by
  simpa [filters.evaluate] using evaluate_loop fs env kinds 0#usize valid

theorem accepts_exactly (env : Slots) (kinds : Slice U8) {entries : List Entry} {d : filters.Decision}
    (established : Outcome env kinds entries d) :
    d = .Accept ↔ ∀ f ∈ entries, Satisfied env kinds f := by
  induction established with
  | done => simp
  | unbound absent =>
    simp only [reduceCtorEq, false_iff]
    intro applies
    obtain ⟨_, present, _⟩ := applies _ List.mem_cons_self
    rw [absent] at present
    cases present
  | reject present wrong =>
    simp only [reduceCtorEq, false_iff]
    intro applies
    obtain ⟨id, bound, holds⟩ := applies _ List.mem_cons_self
    have same := Option.some.inj (present.symm.trans bound)
    subst id
    exact wrong holds
  | pass good _ ih =>
    rw [ih]
    simp [good]

theorem outcome_unique {env : Slots} {kinds : Slice U8} {checks : List Entry}
    {a b : filters.Decision} (x : Outcome env kinds checks a) (y : Outcome env kinds checks b) :
    a = b := by
  induction x generalizing b with
  | done => cases y; rfl
  | unbound absent =>
    cases y with
    | unbound => rfl
    | reject present _ => rw [absent] at present; cases present
    | pass sat _ => obtain ⟨_, present, _⟩ := sat; rw [absent] at present; cases present
  | reject present wrong =>
    cases y with
    | unbound absent => rw [absent] at present; cases present
    | reject => rfl
    | pass sat _ =>
      obtain ⟨other, found, ok⟩ := sat
      have := Option.some.inj (found.symm.trans present)
      subst other
      exact (wrong ok).elim
  | pass sat _ ih =>
    cases y with
    | unbound absent =>
      obtain ⟨_, present, _⟩ := sat
      rw [absent] at present
      cases present
    | reject found wrong =>
      obtain ⟨other, present, ok⟩ := sat
      have := Option.some.inj (present.symm.trans found)
      subst other
      exact (wrong ok).elim
    | pass _ rest => exact ih rest

/-- info: 'MaterializationFilters.evaluates_first_failure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evaluates_first_failure

end MaterializationFilters
