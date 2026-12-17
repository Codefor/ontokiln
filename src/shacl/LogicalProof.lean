import src.shacl.ConstraintsProof

/-! Relate the full stateful Rust child scan and final decision to the
independent list of Boolean answers. Failed children keep their state. -/
open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas
open RDF.Validation.Nested

namespace LogicalList
open Constraints.Source

variable {T E F S : Type} {api : constraints.Check F T E} {state : F → S}
    {call : S → T → Except E Bool × S}

def kind : Op → constraints.Logical
  | .any => .Any
  | .all => .All
  | .one => .ExactlyOne

private theorem counts (call : S → T → Except E Bool × S) (s : S) (xs : List T) :
    Constraints.tally call false s xs =
      (collect call s xs).1.map (fun bs => bs.count true) ∧
    ∀ bs, (collect call s xs).1 = .ok bs → bs.length = xs.length := by
  induction xs generalizing s with
  | nil => simp [Constraints.tally,collect,Except.map]
  | cons x xs ih =>
    rw [Constraints.tally,collect]
    cases c : call s x with
    | mk r next =>
      obtain ⟨a,b⟩ := ih next
      cases r with
      | error => simp [Except.map]
      | ok q =>
        cases e : (collect call next xs).1 with
        | error => cases q <;> simp [a,Except.map,e]
        | ok bs => cases q <;> simp [a,Except.map,e,b bs e]

private theorem verdict (op : Op) (bs : List Bool) :
    decideList op bs = true ↔
      Constraints.satisfied (logical (kind op)) bs.length (bs.count true) := by
  cases op <;> simp [decideList,kind,logical,Constraints.satisfied,
    List.count_pos_iff,List.count_eq_length]

theorem combine_exact
    (law : ∀ f t, api.test f t ⦃ p => (answer p.1,state p.2) = call (state f) t ⦄)
    (op : Op) (xs : Slice T) (f : F) :
    constraints.combine api (kind op) xs f ⦃ r =>
      (answer r.1,state r.2) = combine op call (state f) xs.val ⦄ := by
  unfold constraints.combine combine
  apply Aeneas.Std.WP.spec_bind (scan_correct law xs f)
  rintro ⟨r,next⟩ ⟨a,b⟩
  obtain ⟨total,len⟩ := counts call (state f) xs.val
  rw [total] at a
  dsimp only at a b ⊢
  cases r with
  | Err e =>
    cases t : (collect call (state f) xs.val).1 <;>
      simp [count,Except.map,t] at a
    simp [answer,b,Except.map,a]
  | Ok n =>
    apply Aeneas.Std.WP.spec_bind (logical_correct (kind op) xs.len n)
    intro bad result
    cases t : (collect call (state f) xs.val).1 <;>
      simp [count,Except.map,t] at a
    case ok bs =>
      have size : xs.len.val = bs.length := (len bs t).symm
      rw [size,a,← verdict] at result
      cases bad <;> simp_all [answer,Except.map]

/-- If child answers depend only on the graph and focus, the decision
also agrees with the independent, stateless SHACL operator. -/
theorem combine_semantics
    (law : ∀ f t, api.test f t ⦃ p => (answer p.1,state p.2) = call (state f) t ⦄)
    (op : Op) (xs : Slice T) (f : F) (g : RDF.Validation.Graph) (x : RDF.Term)
    (lookup : T → RDF.Validation.Shape)
    (agrees : ∀ s t, (call s t).1.toOption = lookup t g x) :
    constraints.combine api (kind op) xs f ⦃ r =>
      (answer r.1).toOption = RDF.Validation.logical (logic op) (xs.val.map lookup) g x ⦄ := by
  apply Aeneas.Std.WP.spec_mono (combine_exact law op xs f)
  intro p same
  rw [← logical_exact op g x lookup call agrees (state f),← same]

/-- The by-value callback in Rust's tally drops the state projection.
Observe the result of qualifies and the state of its internal scan on
the same initial input. Both are pure projections, not two sequential
scans. There is no extensionality assumption on the callback. -/
theorem qualifies_state
    (law : ∀ f t, api.test f t ⦃ p => (answer p.1,state p.2) = call (state f) t ⦄)
    (passed : Bool) (xs : Slice T) (f : F) :
    constraints.qualifies api passed xs f ⦃ out =>
      constraints.scan api xs false f ⦃ p =>
        (answer out,state p.2) = siblingDecision passed call (state f) xs.val ⦄ ⦄ := by
  have saved := scan_correct law xs f
  obtain ⟨total,_⟩ := counts call (state f) xs.val
  unfold constraints.qualifies siblingDecision
  apply Aeneas.Std.WP.spec_bind (tally_correct law xs false f)
  intro r a
  rw [total] at a
  cases r with
  | Err e =>
    cases t : (collect call (state f) xs.val).1 <;>
      simp [count,Except.map,t] at a
    simp only [Aeneas.Std.WP.spec_ok]
    apply Aeneas.Std.WP.spec_mono saved
    intro p h
    simp [answer,h.2,t,Except.map,a]
  | Ok n =>
    cases t : (collect call (state f) xs.val).1 <;>
      simp [count,Except.map,t] at a
    case ok bs =>
      cases passed
      · simp only [Bool.false_eq_true, ite_false, Aeneas.Std.WP.spec_ok]
        apply Aeneas.Std.WP.spec_mono saved
        intro p h
        simp [answer,h.2,t,Except.map]
      · simp only [ite_true]
        apply Aeneas.Std.WP.spec_bind (logical_correct .None xs.len n)
        intro bad result
        rw [Aeneas.Std.WP.spec_ok]
        apply Aeneas.Std.WP.spec_mono saved
        intro p h
        have none : bs.any id = false ↔ bs.count true = 0 := by
          simp [List.count_eq_zero]
        simp only [logical,Constraints.satisfied,a] at result
        rw [← none] at result
        cases bad <;> simp_all [answer,Except.map]

end LogicalList
