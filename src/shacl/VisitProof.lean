import src.shacl.BudgetProof

/-! One frame of the production SHACL evaluator. The inner operation
can call further shapes and update the request state before returning.
Observe both the answer and the post-state on every exit. -/
open Aeneas Aeneas.Std ontokiln.shacl
open scoped Aeneas

namespace ShaclBudget.Memo
variable {C K R E : Type} [DecidableEq K]

def reason (errors : Errors E) : budget.Stop → E
  | .Cycle => errors.cycle
  | .Depth => errors.depth
  | .Work => errors.work

def observe (see : C → State K R) (p : core.result.Result R E × C) : Except E R × State K R :=
  (match p.1 with | .Ok r => .ok r | .Err e => .error e, see p.2)

/-- The representation is only constrained at primitive operations.
In particular, no caching, admission or cleanup is assumed of inner. -/
structure Session (api : budget.Session C K R E) (see : C → State K R)
    (errors : Errors E) (body : Body K R E) : Prop where
  hit : ∀ c k, api.cached c k ⦃ r => r = (see c).cache k ⦄
  push : ∀ c k, (see c).depth + 1 ≤ Usize.max →
    api.enter c k ⦃ r => match r.1 with
      | none => (see c).active k = true ∧ see r.2 = see c
      | some d => (see c).active k = false ∧ d.val = (see c).depth + 1 ∧
          see r.2 = enter (see c) k ⦄
  bill : ∀ c n, api.charge c n ⦃ t => see t = { see c with spent := n.val } ⦄
  call : ∀ c k, api.inner c k ⦃ r => observe see r = body (see c) k ⦄
  pop : ∀ c k, api.leave c k ⦃ t => see t = leave (see c) k ⦄
  put : ∀ c k r, api.save c k r ⦃ t => see t = save (see c) k r ⦄
  fail : ∀ why, api.reject why ⦃ e => e = reason errors why ⦄

variable {api : budget.Session C K R E} {see : C → State K R}
    {errors : Errors E} {body : Body K R E}

theorem evaluate_exact (law : Session api see errors body) (c : C) (k : K)
    (depth visits work : Usize) (room : (see c).depth + 1 ≤ Usize.max)
    (current : visits.val = (see c).spent) :
    budget.evaluate api c k depth visits work ⦃ r =>
      observe see r = run errors depth.val work.val body (see c) k ⦄ := by
  unfold budget.evaluate run
  apply Aeneas.Std.WP.spec_bind (law.hit c k)
  intro option found
  rw [← found]
  cases option with
  | some r => simp [observe]
  | none =>
    apply Aeneas.Std.WP.spec_bind (law.push c k room)
    rintro ⟨d,s⟩ started
    cases d with
    | none =>
      obtain ⟨active,eq⟩ := started
      apply Aeneas.Std.WP.spec_bind (law.fail .Cycle)
      intro e err
      simp [observe,active,err,reason,eq]
    | some d =>
      obtain ⟨fresh,level,eq⟩ := started
      change see s = enter (see c) k at eq
      apply Aeneas.Std.WP.spec_bind (admission_exact d depth visits work)
      intro decision allowed
      cases decision with
      | DepthExceeded =>
        have tooDeep : (see c).depth + 1 > depth.val := by omega
        simp only [Aeneas.Std.bind_assoc]
        apply Aeneas.Std.WP.spec_bind (law.fail .Depth)
        intro e err
        simp only [Aeneas.Std.bind_ok]
        apply Aeneas.Std.WP.spec_bind (law.pop s k)
        intro t back
        simp [observe,err,reason,back,eq,balanced _ _ fresh,fresh,tooDeep]
      | WorkExceeded =>
        obtain ⟨within,used⟩ := allowed
        have hd : ¬ (see c).depth + 1 > depth.val := by omega
        have hw : (see c).spent + 1 > work.val := by omega
        simp only [Aeneas.Std.bind_assoc]
        apply Aeneas.Std.WP.spec_bind (law.fail .Work)
        intro e err
        simp only [Aeneas.Std.bind_ok]
        apply Aeneas.Std.WP.spec_bind (law.pop s k)
        intro t back
        simp [observe,err,reason,back,eq,balanced _ _ fresh,fresh,hd,hw]
      | Visit n =>
        obtain ⟨⟨within,space⟩,next⟩ := allowed
        have hd : ¬ (see c).depth + 1 > depth.val := by omega
        have hw : ¬ (see c).spent + 1 > work.val := by omega
        simp only [Aeneas.Std.bind_assoc]
        apply Aeneas.Std.WP.spec_bind (law.bill s n)
        intro t bill
        apply Aeneas.Std.WP.spec_bind (law.call t k)
        rintro ⟨out,u⟩ answer
        rw [bill,eq,next,current] at answer
        rw [← answer]
        apply Aeneas.Std.WP.spec_bind (show Aeneas.Std.Result.ok (u,out) ⦃ r => r = (u,out) ⦄ from
          (Aeneas.Std.WP.spec_ok _).mpr rfl)
        rintro _ rfl
        apply Aeneas.Std.WP.spec_bind (law.pop u k)
        intro v back
        cases out with
        | Err e => simp [observe,fresh,hd,hw,finish,back]
        | Ok rows =>
          apply Aeneas.Std.WP.spec_bind (law.put v k rows)
          intro w saved
          simp [observe,fresh,hd,hw,finish,back,saved]


/-- A realization on the logical state. The only partial conversion is
the checked conversion of the new stack depth to a Rust usize. -/
noncomputable def memory (errors : Errors E) (body : Body K R E) :
    budget.Session (State K R) K R E where
  cached := fun s k => .ok (s.cache k)
  enter := fun s k =>
    if s.active k then .ok (none,s)
    else if h : s.depth + 1 ≤ Usize.max then
      .ok (some (Usize.ofNatCore (s.depth + 1) (by
        have positive := Nat.two_pow_pos UScalarTy.Usize.numBits
        rw [Usize.max_def, Usize.numBits_def] at h
        omega)), enter s k)
    else .fail .panic
  charge := fun s n => .ok {s with spent := n.val}
  inner := fun s k =>
    match body s k with
    | (.ok r,t) => .ok (.Ok r,t)
    | (.error e,t) => .ok (.Err e,t)
  leave := fun s k => .ok (leave s k)
  save := fun s k r => .ok (save s k r)
  reject := fun why => .ok (reason errors why)

theorem session_witness (errors : Errors E) (body : Body K R E) :
    Session (memory errors body) id errors body := by
  constructor
  · intro c k; simp [memory]
  · intro c k room
    change c.depth + 1 ≤ Usize.max at room
    have lt : c.depth < Usize.max := room
    cases h : c.active k <;> simp [memory,h,lt,Usize.ofNatCore_val_eq]
  · intro c n; simp [memory]
  · intro c k
    cases h : body c k with
    | mk result state => cases result <;> simp [memory,h,observe]
  · intro c k; simp [memory]
  · intro c k r; simp [memory]
  · intro why; simp [memory]

theorem evaluate_restores (law : Session api see errors body) (c : C) (k : K)
    (depth visits work : Usize) (room : (see c).depth + 1 ≤ Usize.max)
    (current : visits.val = (see c).spent) (fits : (see c).spent ≤ work.val)
    (inner : Framed body work.val) :
    budget.evaluate api c k depth visits work ⦃ r =>
      Restored (see c) (see r.2) work.val ⦄ := by
  apply Aeneas.Std.WP.spec_mono (evaluate_exact law c k depth visits work room current)
  intro r eq
  have h := run_framed errors depth.val work.val inner (see c) k fits
  rw [← eq] at h
  exact h

end ShaclBudget.Memo
