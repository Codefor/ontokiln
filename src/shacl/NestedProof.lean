import src.shacl.LogicalProof
import src.shacl.VisitProof

/-! Compose extracted visits and list scans recursively. The session
uses a concrete model of the request store. Only the graph and the
extensional leaf tests are supplied by the caller. -/
open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas
open ShaclBudget.Memo RDF RDF.Validation.Nested

namespace NestedSource

abbrev Machine := budget.Session Request Key Bool Issue

def Fits (lookup : Term → Clause) : Prop :=
  ∀ t op names, lookup t = .group op names → names.length ≤ Usize.max

private def counter (n : Nat) (work : Usize) (h : n ≤ work.val) :=
  Usize.ofNatCore n (by have lim := UScalar.hBounds work; omega)

noncomputable def childCheck (api : Machine) (depth work : Usize) (focus : Term) :
    constraints.Check Request Term Issue where
  test := fun s child =>
    if h : s.depth ≤ depth.val ∧ s.spent ≤ work.val then
      budget.evaluate api s (child,focus) depth (counter s.spent work h.2) work
    else .ok (.Err .invalidState,s)

private theorem asAnswer (p : core.result.Result Bool Issue × Request) :
    observe id p = (Constraints.Source.answer p.1,id p.2) := by
  obtain ⟨r,s⟩ := p
  cases r <;> rfl

private theorem call_exact {api : Machine} {body : Eval}
    (law : Session api id errors body) (depth work : Usize) (space : depth.val < Usize.max)
    (focus : Term) (s : Request) (child : Term) :
    (childCheck api depth work focus).test s child ⦃ p =>
      (Constraints.Source.answer p.1,id p.2) = invoke depth.val work.val body s (child,focus) ⦄ := by
  unfold childCheck invoke
  dsimp only
  split
  next h =>
    have room : s.depth + 1 ≤ Usize.max := by omega
    apply Aeneas.Std.WP.spec_mono (evaluate_exact law s (child,focus) depth
      (counter s.spent work h.2) work room (Usize.ofNatCore_val_eq _))
    intro p eq
    rw [asAnswer] at eq
    exact eq
  · simp [Constraints.Source.answer]

noncomputable def handler (g : Validation.Graph) (lookup : Term → Clause) (depth work : Usize) :
    Nat → Machine
  | 0 => memory errors (layer g lookup depth.val work.val 0)
  | fuel + 1 =>
    { memory errors (layer g lookup depth.val work.val (fuel+1)) with
      inner := fun s key =>
        match lookup key.1 with
        | .leaf test =>
          match test g key.2 with
          | none => .ok (.Err .failed,s)
          | some b => .ok (.Ok b,s)
        | .group op names =>
          if h : names.length ≤ Usize.max then
            constraints.combine (childCheck (handler g lookup depth work fuel) depth work key.2)
              (LogicalList.kind op) (Slice.from names h) s
          else .fail .panic }

theorem handler_correct (g : Validation.Graph) (lookup : Term → Clause) (fits : Fits lookup)
    (depth work : Usize) (space : depth.val < Usize.max) (fuel : Nat) :
    Session (handler g lookup depth work fuel) id errors
      (layer g lookup depth.val work.val fuel) := by
  induction fuel with
  | zero => rw [handler]; exact session_witness _ _
  | succ n ih =>
    have m := session_witness errors (layer g lookup depth.val work.val (n+1))
    rw [handler]
    refine ⟨m.hit,m.push,m.bill,?_,m.pop,m.put,m.fail⟩
    intro s key
    dsimp only [id]
    rw [layer]
    dsimp only
    cases eq : lookup key.1 with
    | leaf test => cases h : test g key.2 <;> simp [h,observe,terminal]
    | group op names =>
      have bound := fits _ _ _ eq
      dsimp only
      rw [dite_eq_left bound]
      apply Aeneas.Std.WP.spec_mono (LogicalList.combine_exact
        (state := id) (call := fun t child =>
          invoke depth.val work.val (layer g lookup depth.val work.val n) t (child,key.2))
        (call_exact ih depth work space key.2) op (Slice.from names bound) s)
      intro p same
      rw [Slice.from_val] at same
      rw [asAnswer]
      exact same

theorem nested_exact (g : Validation.Graph) (lookup : Term → Clause) (fits : Fits lookup)
    (depth work : Usize) (space : depth.val < Usize.max) (root : Key) :
    budget.evaluate (handler g lookup depth work depth.val) empty root depth 0#usize work
      ⦃ p => observe id p = validate g lookup depth.val work.val root ∧
        Valid (observe id p).1 ∧ Restored empty p.2 work.val ⦄ := by
  have safe := validate_safe g lookup depth.val work.val root
  unfold validate invoke
  rw [ite_eq_left (by simp [empty])]
  apply Aeneas.Std.WP.spec_mono (evaluate_exact (handler_correct g lookup fits depth work space depth.val) empty root
    depth 0#usize work (by simp [empty]; scalar_tac) (by simp [empty]))
  intro p eq
  change observe id p = run errors depth.val work.val (layer g lookup depth.val work.val depth.val) empty root at eq
  unfold validate invoke at safe
  rw [ite_eq_left (by simp [empty]),← eq] at safe
  exact ⟨eq,safe⟩

end NestedSource
