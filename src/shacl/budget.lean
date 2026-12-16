/-! A new uncached validation visit is legal only within both configured
limits. The work limit includes the visit about to be executed. -/
namespace ShaclBudget

def Allows (depth maxDepth visits maxVisits : Nat) : Prop :=
  depth ≤ maxDepth ∧ visits + 1 ≤ maxVisits

end ShaclBudget

/-! Request-local memoization. The key is the pair (shape, focus). A
completed result is reusable even at a limit. An active key is not an
answer. Only a new visit consumes work, including a visit whose body fails.
Child visits may finish before their caller fails. -/
namespace ShaclBudget.Memo

structure State (K R : Type) where
  cache : K → Option R
  active : K → Bool
  depth : Nat
  spent : Nat

structure Errors (E : Type) where
  cycle : E
  depth : E
  work : E

variable {K R E : Type} [DecidableEq K]

abbrev Body (K R E : Type) := State K R → K → Except E R × State K R

def empty : State K R := ⟨fun _ => none, fun _ => false, 0, 0⟩

def enter (s : State K R) (k : K) : State K R :=
  { s with active := fun i => if i = k then true else s.active i, depth := s.depth + 1 }

def leave (s : State K R) (k : K) : State K R :=
  { s with active := fun i => if i = k then false else s.active i, depth := s.depth - 1 }

def save (s : State K R) (k : K) (r : R) : State K R :=
  { s with cache := fun i => if i = k then some r else s.cache i }

def finish (k : K) (out : Except E R × State K R) : Except E R × State K R :=
  match out with
  | (.error e, t) => (.error e, leave t k)
  | (.ok r, t) => (.ok r, save (leave t k) k r)

def run (errors : Errors E) (depth work : Nat) (body : Body K R E) : Body K R E :=
  fun s k =>
    match s.cache k with
    | some r => (.ok r, s)
    | none =>
      if s.active k then (.error errors.cycle, s)
      else if s.depth + 1 > depth then (.error errors.depth, s)
      else if s.spent + 1 > work then (.error errors.work, s)
      else finish k (body { enter s k with spent := s.spent + 1 } k)

theorem balanced (s : State K R) (k : K) (fresh : s.active k = false) :
    leave (enter s k) k = s := by
  have same : (fun i => if i = k then false else if i = k then true else s.active i) =
      s.active := by
    funext i
    by_cases h : i = k <;> simp [h, fresh]
  simp only [leave, enter, Nat.add_sub_cancel, same]

end ShaclBudget.Memo

namespace ShaclBudget.Memo
variable {K R E : Type} [DecidableEq K]

/-- A child invocation restores its caller's stack and never rolls back
work. Cached keys and active keys of the caller are protected. -/
structure Restored (s t : State K R) (work : Nat) : Prop where
  stack : t.active = s.active
  level : t.depth = s.depth
  billed : s.spent ≤ t.spent
  limit : t.spent ≤ work
  kept : ∀ i, s.active i = true ∨ s.cache i ≠ none → t.cache i = s.cache i

omit [DecidableEq K] in
theorem unchanged (s : State K R) (work : Nat) (ok : s.spent ≤ work) :
    Restored s s work := ⟨rfl,rfl,Nat.le_refl _,ok,fun _ _ => rfl⟩

omit [DecidableEq K] in
theorem compose {s t u : State K R} {work : Nat}
    (a : Restored s t work) (b : Restored t u work) : Restored s u work := by
  refine ⟨b.stack.trans a.stack, b.level.trans a.level, Nat.le_trans a.billed b.billed, b.limit, ?_⟩
  intro i protect
  have eq := a.kept i protect
  exact (b.kept i (by rwa [a.stack,eq])).trans eq

/-- The hypothesis is local to the body, which may itself be an arbitrary
sequence of nested calls. The caller owns the only publication of its key. -/
def Framed (body : Body K R E) (work : Nat) : Prop :=
  ∀ s k, s.spent ≤ work → Restored s (body s k).2 work

theorem run_framed (errors : Errors E) (depth work : Nat) {body : Body K R E}
    (inner : Framed body work) : Framed (run errors depth work body) work := by
  intro s k fits
  have idle := unchanged s work fits
  unfold run
  split
  · exact idle
  next miss =>
    split
    · exact idle
    next ac =>
      have fresh : s.active k = false := by simpa using ac
      split
      · exact idle
      split
      · exact idle
      next room =>
        let start := { enter s k with spent := s.spent + 1 }
        have law := inner start k (Nat.le_of_not_gt room)
        change Restored s (finish k (body start k)).2 work
        generalize h : body start k = p at law ⊢
        obtain ⟨out,t⟩ := p
        change Restored start t work at law
        have level : t.depth - 1 = s.depth := by rw [law.level]; simp [start,enter]
        have stack : (leave t k).active = s.active := by
          rw [← congrArg State.active (balanced s k fresh)]
          simp only [leave,law.stack,start]
        have billed : s.spent ≤ t.spent := Nat.le_trans (Nat.le_succ _) law.billed
        have kept : ∀ i, s.active i = true ∨ s.cache i ≠ none → i ≠ k ∧ t.cache i = s.cache i := by
          intro i protect
          have ne : i ≠ k := by rintro rfl; simp [miss,fresh] at protect
          exact ⟨ne,law.kept i (by simpa [start,enter,ne] using protect)⟩
        cases out with
        | error => exact ⟨stack,level,billed,law.limit,fun i p => (kept i p).2⟩
        | ok r =>
          refine ⟨stack,level,billed,law.limit,?_⟩
          intro i protect
          obtain ⟨ne,eq⟩ := kept i protect
          simp [finish,save,leave,ne,eq]

end ShaclBudget.Memo
