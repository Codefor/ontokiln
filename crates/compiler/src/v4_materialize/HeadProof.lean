import crates.compiler.src.v4_materialize.FilterProof

/-! Contract of the actual terminal evaluator, including filter precedence,
resolved coordinates, default-graph placement, and destination term kinds. -/

open Aeneas Aeneas.Std ontokiln_compiler.v4_materialize
open RuleBinding.Source MaterializationFilters
open scoped Aeneas

namespace RuleHead

set_option maxHeartbeats 600000

def defaultGraph : U32 := 4294967295#u32

private theorem sentinel : core.num.U32.MAX = defaultGraph := by decide

def GraphPlacement (s p o : U32) : Prop :=
  s ≠ defaultGraph ∧ p ≠ defaultGraph ∧ o ≠ defaultGraph

def KindValid (kinds : Slice U8) (g s p : U32) : Prop :=
  Holds .resource (tagOf kinds s).val ∧ tagOf kinds p = 73#u8 ∧
    (g = defaultGraph ∨ Holds .resource (tagOf kinds g).val)

def HeadOutcome (kinds : Slice U8) (a b c d : Option U32) :
    head.Decision → Prop
  | .UnboundHead => a = none ∨ b = none ∨ c = none ∨ d = none
  | .DefaultInTerm =>
    ∃ g s p o, a = some g ∧ b = some s ∧ c = some p ∧ d = some o ∧ ¬ GraphPlacement s p o
  | .InvalidKind =>
    ∃ g s p o, a = some g ∧ b = some s ∧ c = some p ∧ d = some o ∧
      GraphPlacement s p o ∧ ¬ KindValid kinds g s p
  | .Emit q =>
    ∃ g s p o, a = some g ∧ b = some s ∧ c = some p ∧ d = some o ∧
      GraphPlacement s p o ∧ KindValid kinds g s p ∧ q.val = [g, s, p, o]
  | _ => False

private theorem instantiate_bound (kinds : Slice U8) (g s p o : U32) :
    head.instantiate (some g) (some s) (some p) (some o) kinds ⦃ outcome =>
      HeadOutcome kinds (some g) (some s) (some p) (some o) outcome ⦄ := by
  unfold head.instantiate
  simp only [sentinel]
  split <;> rename_i hs
  · simp [HeadOutcome, GraphPlacement, hs]
  split <;> rename_i hp
  · simp [HeadOutcome, GraphPlacement, hp]
  split <;> rename_i ho
  · simp [HeadOutcome, GraphPlacement, ho]
  have placed : GraphPlacement s p o := ⟨hs, hp, ho⟩
  apply Aeneas.Std.WP.spec_bind (read_kind kinds s)
  intro st hst
  subst st
  apply Aeneas.Std.WP.spec_bind (holds_correct .Resource (tagOf kinds s))
  intro subject hsubject
  cases subject
  case false => simp [HeadOutcome, placed, KindValid, ← show false = true ↔
        Holds .resource (tagOf kinds s).val from hsubject]
  have ks : Holds .resource (tagOf kinds s).val := hsubject.mp rfl
  simp only [↓reduceIte]
  apply Aeneas.Std.WP.spec_bind (read_kind kinds p)
  intro pt hpt
  subst pt
  simp only [bne_iff_ne]
  split <;> rename_i kp
  · simp [HeadOutcome, placed, KindValid, kp]
  have isIri := Classical.not_not.mp kp
  split <;> rename_i hg
  · apply Aeneas.Std.WP.spec_bind (read_kind kinds g)
    intro gt hgt
    subst gt
    apply Aeneas.Std.WP.spec_bind (holds_correct .Resource (tagOf kinds g))
    intro graph hgraph
    cases graph
    · have kg : ¬ Holds .resource (tagOf kinds g).val := fun h => Bool.false_ne_true (hgraph.mpr h)
      simp only [Bool.false_eq_true, ↓reduceIte, Aeneas.Std.WP.spec_ok]
      exact ⟨g, s, p, o, rfl, rfl, rfl, rfl, placed, fun kind =>
        kind.2.2.elim hg (fun ok => kg ok)⟩
    · have kg : Holds .resource (tagOf kinds g).val := hgraph.mp rfl
      simp only [↓reduceIte, Aeneas.Std.WP.spec_ok]
      exact ⟨g, s, p, o, rfl, rfl, rfl, rfl, placed, ⟨ks, isIri, .inr kg⟩, rfl⟩
  · rw [Aeneas.Std.WP.spec_ok]
    exact ⟨g, s, p, o, rfl, rfl, rfl, rfl, placed,
      ⟨ks, isIri, .inl (Classical.not_not.mp hg)⟩, rfl⟩

theorem instantiate_correct (kinds : Slice U8) (g s p o : Option U32) :
    head.instantiate g s p o kinds ⦃ outcome => HeadOutcome kinds g s p o outcome ⦄ := by
  cases g with
  | none =>
    rw [head.instantiate, Aeneas.Std.WP.spec_ok]
    exact .inl rfl
  | some g =>
    cases s with
    | none =>
      rw [head.instantiate, Aeneas.Std.WP.spec_ok]
      exact .inr (.inl rfl)
    | some s =>
      cases p with
      | none =>
        rw [head.instantiate, Aeneas.Std.WP.spec_ok]
        exact .inr (.inr (.inl rfl))
      | some p =>
        cases o with
        | none =>
          rw [head.instantiate, Aeneas.Std.WP.spec_ok]
          exact .inr (.inr (.inr rfl))
        | some o => exact instantiate_bound _ _ _ _ _

def Completed (h : Atom) (checks : List Entry) (env : Slots) (kinds : Slice U8) :
    head.Decision → Prop
  | .Skip => Outcome env kinds checks .Reject
  | .UnboundFilter => Outcome env kinds checks .Unbound
  | d => Outcome env kinds checks .Accept ∧
    HeadOutcome kinds (valueOf env (atCell h 0)) (valueOf env (atCell h 1))
      (valueOf env (atCell h 2)) (valueOf env (atCell h 3)) d

theorem evaluate_correct (h : Atom) (checks : Slice Entry) (env : Slots) (kinds : Slice U8)
    (headValid : Valid h env) (checksValid : ∀ f ∈ checks.val, f.2.val < env.val.length) :
    head.evaluate h checks env kinds ⦃ d => Completed h checks.val env kinds d ⦄ := by
  unfold head.evaluate
  apply Aeneas.Std.WP.spec_bind (evaluates_first_failure checks env kinds checksValid)
  intro filter filterOk
  cases filter with
  | Reject => simpa [Completed] using filterOk
  | Unbound => simpa [Completed] using filterOk
  | Accept =>
    apply Aeneas.Std.WP.spec_bind (atom_pattern_correct h env headValid)
    intro pat hp
    have getValue (i : Usize) (hi : i.val < 4) :
        Aeneas.Std.Array.index_usize pat i ⦃ r => r = valueOf env (atCell h i.val) ⦄ := by
      have inPat : i.val < pat.val.length := by simpa using hi
      apply Aeneas.Std.WP.spec_mono (Aeneas.Std.Array.index_usize_spec pat i (by simpa using hi))
      intro r hr
      have hit := hp ⟨i.val, hi⟩
      simpa [atBinding, List.getElem?_eq_getElem inPat, ← hr] using hit
    apply Aeneas.Std.WP.spec_bind (getValue 0#usize (by decide))
    rintro a rfl
    apply Aeneas.Std.WP.spec_bind (getValue 1#usize (by decide))
    rintro b rfl
    apply Aeneas.Std.WP.spec_bind (getValue 2#usize (by decide))
    rintro c rfl
    apply Aeneas.Std.WP.spec_bind (getValue 3#usize (by decide))
    rintro d rfl
    apply Aeneas.Std.WP.spec_mono (instantiate_correct _ _ _ _ _)
    intro result spec
    cases result <;> first | exact ⟨filterOk, spec⟩ | exact spec.elim

private theorem head_unique (kinds : Slice U8) (g s p o : Option U32)
    {a b : head.Decision} (x : HeadOutcome kinds g s p o a)
    (y : HeadOutcome kinds g s p o b) : a = b := by
  cases a <;> cases b <;> try rfl
  all_goals simp only [HeadOutcome] at x y
  all_goals first
    | (congr 1; apply (Aeneas.Std.Array.eq_iff _ _).mpr; grind)
    | (exfalso; grind)

theorem completed_unique {h : Atom} {checks : List Entry} {env : Slots} {kinds : Slice U8}
    {a b : head.Decision} (x : Completed h checks env kinds a) (y : Completed h checks env kinds b) :
    a = b := by
  cases a <;> cases b <;> first | rfl |
    (simp only [Completed] at x y; solve
      | exact head_unique _ _ _ _ _ x.2 y.2
      | cases outcome_unique x y
      | cases outcome_unique x.1 y
      | cases outcome_unique x y.1)

/-- info: 'RuleHead.evaluate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms evaluate_correct

end RuleHead
