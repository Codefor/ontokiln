import DecisionRust
import src.engine.ContractDecisions
import crates.compiler.src.v4_materialize

namespace CoreV4.AP14

open Materialization

theorem hit (id fmt digest : String) (base : Option String)
    (id' fmt' digest' : String) (base' : Option String) (actual : String) :
    (Captured.reuse id fmt digest base id' fmt' digest' base' && Captured.fresh actual digest') =
    (ContractDecisions.reusable (decide (id = id')) (decide (fmt = fmt'))
      (decide (digest = digest')) (decide (base = base')) && decide (actual = digest')) := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.reuse, Captured.fresh, ContractDecisions.reusable, and_assoc]

theorem unchanged_recipe (current old : String) (removed : Nat) :
    (!Captured.recipeChanged current old && !Captured.recompute removed) = true ↔
      current = old ∧ removed = 0 := by
  simp [Captured.recipeChanged, Captured.recompute]

/-- For a ground rule the body predicate filter over-approximates every
premise (a variable predicate invalidates its head unconditionally). -/
def propagate {α : Type} [DecidableEq α] (seen : List α) (r : Rule α) : List α :=
  if r.body.any (fun x => decide (x ∈ seen)) && decide (r.head ∉ seen)
  then r.head :: seen else seen

theorem sweep_grows {α : Type} [DecidableEq α] (rs : List (Rule α)) (seen : List α) :
    seen.length ≤ (rs.foldl propagate seen).length := by
  induction rs generalizing seen with
  | nil => exact Nat.le_refl _
  | cons r rest ih =>
    refine Nat.le_trans ?_ (ih (propagate seen r))
    unfold propagate
    split <;> simp

/-- Only insertion is possible. An unchanged size certifies every dependency
even if its consumer appeared earlier than its producer in the pass. -/
theorem fixed {α : Type} [DecidableEq α] (rs : List (Rule α)) (seen : List α)
    (stable : (rs.foldl propagate seen).length = seen.length) :
    ∀ r ∈ rs, ∀ x ∈ r.body, x ∈ seen → r.head ∈ seen := by
  induction rs with
  | nil => simp
  | cons r rest ih =>
    have step := sweep_grows rest (propagate seen r)
    rw [List.foldl_cons] at stable
    have same : propagate seen r = seen := by
      rw [stable] at step
      unfold propagate at step ⊢
      split <;> simp_all only [↓reduceIte, List.length_cons] <;> omega
    rw [same] at stable
    intro t ht x hx present
    rcases List.mem_cons.mp ht with eq | later
    · subst t
      by_cases member : r.head ∈ seen
      · exact member
      · have trigger : r.body.any (fun y => decide (y ∈ seen)) = true :=
          List.any_eq_true.mpr ⟨x, hx, by simpa using present⟩
        have size := congrArg List.length same
        simp [propagate, trigger, member] at size
    · exact ih stable t later x hx present

/-- Dirty includes changed assertions. At the last sweep, every rule
reading a dirty fact has a dirty head. No assumption about the result of
the partial saturation is needed. Facts here are already remapped. -/
theorem rederive {α : Type} [DecidableEq α] (domain : List α)
    (rules : List (Rule α)) (old seed previous affected : List α)
    (dirty : α → Bool) (marks : ∀ x, dirty x = true ↔ x ∈ affected)
    (prior : LeastClosure rules old previous)
    (removed : ∀ x ∈ old, x ∉ seed → dirty x = true)
    (added : ∀ x ∈ seed, x ∉ old → dirty x = true)
    (stable : (rules.foldl propagate affected).length = affected.length)
    (newIn : Within seed domain) (oldIn : Within previous domain)
    (heads : ∀ r ∈ rules, r.head ∈ domain) (positive : ∀ r ∈ rules, r.body ≠ []) :
    ∃ result, materialize domain (rules.filter fun r => Captured.active (dirty r.head))
      (seed ++ previous.filter fun x => Captured.keep (dirty x)) = some result ∧
      LeastClosure rules seed result := by
  unfold Captured.active Captured.keep
  have covered : Within (seed ++ previous.filter fun x => !dirty x) domain := by
    intro x hx
    rcases List.mem_append.mp hx with fresh | saved
    · exact newIn fresh
    · exact oldIn (List.mem_filter.mp saved).1
  obtain ⟨result, done, least⟩ := materialize_returns_least_closure domain
    (rules.filter fun r => dirty r.head) _ covered
    (fun r hr => heads r (List.mem_filter.mp hr).1)
    (fun r hr => positive r (List.mem_filter.mp hr).1)
  refine ⟨result, done, partition_rebuild rules old seed previous result dirty prior ?_ ?_ least⟩
  · intro x hx
    constructor
    · intro prev
      by_cases h : x ∈ seed
      · exact h
      · have := removed x prev h
        simp [hx] at this
    · intro fresh
      by_cases h : x ∈ old
      · exact h
      · have := added x fresh h
        simp [hx] at this
  · intro r hr clean x hx
    cases h : dirty x with
    | false => rfl
    | true =>
      have := (marks r.head).mpr (fixed rules affected stable r hr x hx ((marks x).mp h))
      simp [clean] at this

theorem counter14 : Captured.reuse "a" "ttl" "d" (some "one") "a" "ttl" "d" (some "two") = false := by decide

end CoreV4.AP14
