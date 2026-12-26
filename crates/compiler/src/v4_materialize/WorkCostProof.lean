import DecisionRust
import src.engine.Cost

/-! K7. DFS work by level, with a separate bound on complete bindings.
Widths are per incoming binding. A rejected candidate is still a visit.
The source guard determines whether the first level is ever reached. -/
namespace Cost.Materialization

theorem counterguard : Captured.fixedPivot 1 = true := by decide
theorem countervariable : Captured.variablePivot = true := by decide

def active : Option Nat → Bool
  | none => Captured.variablePivot
  | some n => Captured.fixedPivot n

theorem active_exact (b : Option Nat) : active b = tryPivot b := by
  cases b with
  | none => rfl
  | some n => cases n <;> simp [active, tryPivot, Captured.fixedPivot]

/-- A level groups the cursor visits for all incoming environments. The
accepted prefixes alone recurse. This includes partial traversals on error.
The last count records bindings sent to the head, before deduplication. -/
inductive Levels : Nat → List Nat → Nat → Nat → Nat → Prop where
  | nil (parents) : Levels parents [] 0 0 parents
  | cons {parents width seen accepted rest joined done : Nat} {widths : List Nat}
      (cursor : seen ≤ parents * width) (compatible : accepted ≤ seen)
      (more : Levels accepted widths rest joined done) :
      Levels parents (width :: widths) (seen + rest) (accepted + joined) done

theorem level_bound {parents seen joined done : Nat} {widths : List Nat}
    (trace : Levels parents widths seen joined done) :
    joined ≤ seen ∧ seen ≤ parents * visits widths ∧ done ≤ parents * leaves widths := by
  induction trace with
  | nil => simp [visits, leaves]
  | @cons parents width seen accepted rest joined done widths cursor compatible _ ih =>
    have children := Nat.le_trans compatible cursor
    refine ⟨Nat.add_le_add compatible ih.1, ?_, ?_⟩
    · rw [visits, Nat.mul_add, ← Nat.mul_assoc]
      exact Nat.add_le_add cursor (Nat.le_trans ih.2.1 (Nat.mul_le_mul_right _ children))
    · rw [leaves, ← Nat.mul_assoc]
      exact Nat.le_trans ih.2.2 (Nat.mul_le_mul_right _ children)

/-- A round charges each pivot once. Starting with zero parents forces
all the counters of an inactive pivot to zero, even for a late pivot. -/
inductive Round : List (Option Nat × List Nat) → Nat → Nat → Prop where
  | nil : Round [] 0 0
  | cons {bucket widths seen joined done plan rest hits}
      (pivot : Levels (if active bucket then 1 else 0) widths seen joined done)
      (later : Round plan rest hits) :
      Round ((bucket, widths) :: plan) (seen + rest) (joined + hits)

theorem round_bound {plan seen joined} (trace : Round plan seen joined) :
    joined ≤ seen ∧ seen ≤ roundVisits plan := by
  induction trace with
  | nil => simp [roundVisits]
  | @cons b ws seen joined done plan rest hits pivot _ ih =>
    have level := level_bound pivot
    refine ⟨Nat.add_le_add level.1 ih.1, ?_⟩
    have h := level.2.1
    rw [active_exact] at h
    cases e : tryPivot b <;> simpa [roundVisits, e] using Nat.add_le_add h ih.2

/-- Set difference on unique emissions. Sorting the next delta leaves
this count unchanged. Already-known outputs cannot advance saturation. -/
theorem frontier_count {α : Type} [DecidableEq α] (known output : List α)
    (unique : output.Nodup) :
    (newFacts known output).Nodup ∧ (newFacts known output).length ≤ output.length ∧
    (∀ q, q ∈ newFacts known output ↔ q ∈ output ∧ q ∉ known) ∧
    ((newFacts known output).length = 0 ↔ output ⊆ known) := by
  refine ⟨unique.filter _, List.length_filter_le _ _, ?_, ?_⟩
  · simp [newFacts]
  · rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    simp [newFacts, List.subset_def]

end Cost.Materialization
