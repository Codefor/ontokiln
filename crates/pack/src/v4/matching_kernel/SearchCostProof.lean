import DecisionRust
import src.engine.Cost
import crates.pack.src.v4.dataset_union

/-! Work semantics of matching_kernel::{partition,range,Matches::next}.
The AST checker fixes both calls, the single probe per loop and the final
probe. Branches can change base but never size. P1/P2 supply valid intervals. -/
namespace Cost.Search

/-- Fuel makes nonprogress observable instead of assuming loop termination. -/
def probes : Nat → Nat → Option Nat
  | _, 0 => some 0
  | _, 1 => some 1
  | 0, _+2 => none
  | fuel+1, n+2 => (probes fuel (n+2 - Captured.cut (n+2))).map Nat.succ

theorem countercut : probes 3 8 = some 4 := by decide

theorem halves (n : Nat) (h : 1 < n) :
    0 < Captured.cut n ∧ Captured.cut n < n ∧
    height n = height (n - Captured.cut n) + 1 := by
  unfold Captured.cut
  refine ⟨by omega, by omega, ?_⟩
  by_cases small : n ≤ 3
  · have cases : n = 2 ∨ n = 3 := by omega
    rcases cases with rfl | rfl <;> decide
  unfold height
  rw [ite_eq_right (by omega), ite_eq_right (by omega), Nat.log2_def (n-1), ite_eq_left (by omega)]
  rw [show (n-1)/2 = n - n/2 - 1 by omega]

/-- A witnessed, terminating count for either search, independent of keys. -/
theorem exact_probes (fuel n : Nat) (h : height n ≤ fuel) :
    probes fuel n = some (boundProbes n) := by
  induction fuel generalizing n with
  | zero =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n+2 => have := halves (n+2) (by omega); omega
  | succ fuel ih =>
    match n with
    | 0 => rfl
    | 1 => rfl
    | n+2 =>
      obtain ⟨_, lt, eq⟩ := halves (n+2) (by omega)
      rw [probes, ih _ (by omega)]
      simp only [boundProbes, Option.map_some, ite_eq_right (show n+2 ≠ 0 by omega),
        ite_eq_right (show n+2 - Captured.cut (n+2) ≠ 0 by omega), eq]

/-- A prefix of physical visits, possibly split across many next() calls.
Early return, failed view checks and duplicate suppression do not rewind. -/
inductive Visits (hi : Nat) : Nat → Nat → Prop where
  | pause (lo) : Visits hi lo 0
  | visit {lo k} : lo < hi → Visits hi (lo + Captured.stride) k → Visits hi lo (k+1)

theorem scan_bound {lo hi k : Nat} (v : Visits hi lo k) : k ≤ hi-lo := by
  induction v with
  | pause => omega
  | visit h _ ih => unfold Captured.stride at ih; omega

/-- A checked default-union pull lends the existing cursor a prefix of its
physical interval. Each visit in that window uses the unchanged iterator. -/
theorem checked_union_window (lo hi k : Nat) (v : Visits (min hi (lo + Captured.unionWindow)) lo k) :
    k ≤ 256 ∧ k ≤ hi - lo := by
  have bound := scan_bound v
  have le := Nat.min_le_right hi (lo + Captured.unionWindow)
  have hiBound := Nat.min_le_left hi (lo + Captured.unionWindow)
  unfold Captured.unionWindow at *
  omega

theorem checked_union_progress (lo hi limit : Nat) (pending : lo < hi) (fits : hi ≤ limit) :
    lo < min hi (min limit (lo + Captured.unionWindow)) ∧
      min hi (min limit (lo + Captured.unionWindow)) = min hi (lo + Captured.unionWindow) := by
  unfold Captured.unionWindow
  constructor <;> omega

/-- Adjacent deduplication can pause at any physical boundary while carrying
the last visible key. An empty or filtered prefix preserves the old key. -/
theorem checked_union_resume (previous : Option DatasetUnion.Triple)
    (xs ys : List DatasetUnion.Triple) :
    DatasetUnion.adjacent previous (xs ++ ys) =
      DatasetUnion.adjacent previous xs ++ DatasetUnion.adjacent (xs.getLast? <|> previous) ys := by
  induction xs generalizing previous with
  | nil => rfl
  | cons x xs ih =>
    have last : ((x :: xs).getLast? <|> previous) = (xs.getLast? <|> some x) := by
      cases xs <;> rfl
    rw [last, List.cons_append, DatasetUnion.adjacent, DatasetUnion.adjacent, ih (some x)]
    split <;> simp_all only [List.cons_append]

theorem counterunionwindow : Captured.unionWindow = 256 := by decide

def execute (keyed : Bool) (n visits : Nat) : Option Nat := do
  if !keyed then return visits
  let a ← probes (height n) n
  let b ← probes (height n) n
  return a + b + visits

theorem lookup (keyed : Bool) (n lo hi k : Nat) (fits : hi ≤ n)
    (v : Visits hi lo k) :
    ∃ w, execute keyed n k = some w ∧ w ≤ work keyed n (hi-lo) := by
  have := scan_bound v
  cases keyed <;> simp [execute, work, exact_probes _ _ (Nat.le_refl _)] <;> omega

/-- Repeated indexed lookups, e.g. one probe per incoming binding. This
bounds the access work only. It does not promise a particular join plan. -/
theorem repeated (n : Nat) (ranges : List (Nat × Nat × Nat))
    (ok : ∀ r ∈ ranges, r.2.1 ≤ n ∧ Visits r.2.1 r.1 r.2.2) :
    ∃ costs, (ranges.mapM fun r => execute true n r.2.2) = some costs ∧
      costs.sum ≤ ranges.length * (2 * boundProbes n) +
        (ranges.map fun r => r.2.1 - r.1).sum := by
  induction ranges with
  | nil => exact ⟨[], rfl, by simp⟩
  | cons r rs ih =>
    obtain ⟨fits, v⟩ := ok r (by simp)
    obtain ⟨w, eq, le⟩ := lookup true n r.1 r.2.1 r.2.2 fits v
    obtain ⟨ws, eqs, les⟩ := ih (fun t ht => ok t (by simp [ht]))
    refine ⟨w::ws, ?_, ?_⟩
    · simp [List.mapM_cons, eq, eqs]
    · simp only [work, ite_true] at le
      simp only [List.sum_cons, List.length_cons, List.map_cons]
      rw [Nat.succ_mul]
      omega

end Cost.Search
