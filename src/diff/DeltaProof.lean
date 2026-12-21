import DecisionRust
import src.diff
import src.engine.ContractDecisions

namespace CoreV4.AP16

theorem multiplicity (before after : Nat) :
    let delta := Captured.balance before after
    (if Captured.removed delta then delta.natAbs else 0) = ContractDecisions.removalCount before after ∧
    (if Captured.removed delta then 0 else delta.natAbs) = after - before := by
  simp [Captured.balance, Captured.removed, ContractDecisions.removalCount]
  split <;> omega

theorem samples (count limit shown : Nat) (bounded : shown ≤ limit) :
    shown + Captured.sample count limit shown = min (shown + count) limit := by
  unfold Captured.sample
  omega

theorem complete_only (a b complete : Nat) :
    (Captured.complete a complete && Captured.complete b complete) = true ↔
      a = complete ∧ b = complete := by
  simp [Captured.complete]

/-- Production counts by key. The product model independently erases
one matching occurrence at a time and does not know signed counters. -/
theorem per_key {α : Type} [DecidableEq α] (a b : List α) (x : α) :
    let delta := Captured.balance (a.count x) (b.count x)
    (if Captured.removed delta then delta.natAbs else 0) = (ProductDiff.excess a b).count x ∧
    (if Captured.removed delta then 0 else delta.natAbs) = (ProductDiff.excess b a).count x := by
  simp only [ProductDiff.excess_count]
  exact multiplicity _ _

theorem counter16side : Captured.removed (-1) = true ∧ Captured.removed 1 = false := by decide

theorem counter16 : Captured.balance 2 1 = -1 := by decide

open ProductDiff
variable {α : Type} [DecidableEq α]

/-- The ghost full stream includes even the items hidden by the sample cap.
Each map key is visited once. Its position in the map is immaterial. -/
def expand (keys : List α) (weight : α → Nat) :=
  keys.flatMap fun x => List.replicate (weight x) x

theorem frequency (keys : List α) (weight : α → Nat) (x : α) :
    (expand keys weight).count x = keys.count x * weight x := by
  induction keys with
  | nil => simp [expand]
  | cons y ys ih =>
    rw [show expand (y::ys) weight = List.replicate (weight y) y ++ expand ys weight from rfl,
        List.count_append, ih, List.count_replicate, List.count_cons]
    by_cases h : y = x <;> simp [h, Nat.add_mul, Nat.add_comm]

def sampleStream (all : List α) (limit : Nat) : Direction α :=
  ⟨all.length, all.take limit⟩

omit [DecidableEq α] in
theorem sample_append (prior : List α) (x : α) (n limit : Nat) :
    (prior ++ List.replicate n x).take limit =
      prior.take limit ++ List.replicate (Captured.sample n limit (prior.take limit).length) x := by
  rw [List.take_append, List.take_replicate, List.length_take]
  unfold Captured.sample
  congr 2
  omega

theorem exact_stream (a b keys : List α) (weight : α → Nat) (limit : Nat)
    (unique : keys.Nodup) (covers : ∀ x ∈ a, x ∈ keys)
    (correct : ∀ x, weight x = a.count x - b.count x) :
    Exact a b limit (sampleStream (expand keys weight) limit) := by
  have freq : ∀ x, (expand keys weight).count x = a.count x - b.count x := by
    intro x
    rw [frequency, unique.count, correct]
    split
    · simp
    · rename_i h
      rw [List.count_eq_zero_of_not_mem (fun hx => h (covers x hx))]
      simp
  exact ⟨⟨_, rfl, freq⟩, List.length_take,
    fun x => by rw [← freq]; exact List.Sublist.count_le x (List.take_sublist _ _)⟩

def weight (a b : List α) (minus : Bool) (x : α) :=
  let n := Captured.balance (a.count x) (b.count x)
  if Captured.removed n = minus then n.natAbs else 0

theorem bag (a b keys : List α) (limit : Nat)
    (unique : keys.Nodup) (keys_of_map : ∀ x ∈ a ++ b, x ∈ keys) :
    Correct a b limit
      ⟨sampleStream (expand keys (weight a b true)) limit,
       sampleStream (expand keys (weight a b false)) limit, a != b⟩ := by
  refine ⟨exact_stream _ _ _ _ _ unique (fun x h => keys_of_map x (List.mem_append_left _ h)) ?_,
    exact_stream _ _ _ _ _ unique (fun x h => keys_of_map x (List.mem_append_right _ h)) ?_, by simp⟩
  · intro x
    exact (multiplicity _ _).1
  · intro x
    unfold weight
    have h := (multiplicity (a.count x) (b.count x)).2
    simp only [Bool.eq_false_iff]
    split <;> simp_all

/-- None as a view means closure. None as a cell means absence. -/
def visible (view cell : Option Bool) : Bool :=
  cell.isSome && (view.isNone || view == cell)

def record (add : Bool) (v a b : Option Bool) :=
  let src := if add then b else a
  Captured.change a b && src.isSome &&
    (if v.isNone then (if add then Captured.arrived a b else Captured.gone a b) else v == src)

theorem transition (v a b : Option Bool) :
    record false v a b = (visible v a && !visible v b) ∧
    record true v a b = (visible v b && !visible v a) := by
  cases v <;> cases a <;> cases b <;> simp [record, Captured.change, Captured.gone,
    Captured.arrived, visible] <;> grind

abbrev Row := Nat × Bool
abbrev Event := Nat × Option Bool × Option Bool

/-- Relative rank of a decoded GSPO in the union order, with default last.
Only the smaller key is consumed, except on equality. -/
def align : List Row → List Row → List Event
  | [], ys => ys.map fun y => (y.1, none, some y.2)
  | xs, [] => xs.map fun x => (x.1, some x.2, none)
  | x::xs, y::ys =>
    if x.1 < y.1 then (x.1, some x.2, none) :: align xs (y::ys)
    else if y.1 < x.1 then (y.1, none, some y.2) :: align (x::xs) ys
    else (x.1, some x.2, some y.2) :: align xs ys
termination_by xs ys => xs.length + ys.length

def left (e : Event) := e.2.1.map (e.1, ·)
def right (e : Event) := e.2.2.map (e.1, ·)

theorem cursors (xs ys : List Row) :
    (align xs ys).filterMap left = xs ∧ (align xs ys).filterMap right = ys := by
  induction xs, ys using align.induct with
  | case1 ys =>
    rw [align]
    induction ys <;> simp only [List.map_cons, List.filterMap_cons, List.map_nil,
      List.filterMap_nil, left, right, Option.map] at * <;> grind
  | case2 xs h =>
    rw [align] <;> try assumption
    clear h
    induction xs <;> simp only [List.map_cons, List.filterMap_cons, List.map_nil,
      List.filterMap_nil, left, right, Option.map] at * <;> grind
  | case3 x xs y ys lt ih => simp [align, lt, left] at *; exact ih
  | case4 x xs y ys ge lt ih => simp [align, ge, lt, right] at *; exact ih
  | case5 x xs y ys ge le ih =>
    have h : x.1 = y.1 := by omega
    rw [align, ite_eq_right ge, ite_eq_right le]
    simp [left, right] at *
    grind

theorem modes (a b e : Bool) :
    Captured.shapes a b e = true ↔ (a ∧ b) ∨ (¬a ∧ ¬b ∧ ¬e) := by
  revert a b e
  decide

theorem columns (a b : List String) :
    Captured.projection a b = true ↔ a = b := by simp [Captured.projection]

def Sorted (xs : List Row) := xs.Pairwise fun x y => x.1 < y.1

private theorem greater (xs ys : List Row) (k : Nat)
    (a : ∀ x ∈ xs, k < x.1) (b : ∀ y ∈ ys, k < y.1) :
    ∀ e ∈ align xs ys, k < e.1 := by
  intro e h
  have c := cursors xs ys
  rcases e with ⟨i, old, new⟩
  cases old with
  | some v =>
    apply a (i,v)
    rw [← c.1]
    exact List.mem_filterMap.mpr ⟨_, h, rfl⟩
  | none =>
    cases new with
    | some v =>
      apply b (i,v)
      rw [← c.2]
      exact List.mem_filterMap.mpr ⟨_, h, rfl⟩
    | none =>
      clear a b c
      induction xs, ys using align.induct <;> rw [align] at h <;> grind

private theorem follows (x y : Row) (ys : List Row) (lt : x.1 < y.1)
    (s : Sorted (y::ys)) : ∀ z ∈ y::ys, x.1 < z.1 := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | mem
  · exact lt
  exact Nat.lt_trans lt ((List.pairwise_cons.mp s).1 z mem)

theorem once_per_key (xs ys : List Row) (a : Sorted xs) (b : Sorted ys) :
    (align xs ys).Pairwise (fun x y => x.1 < y.1) := by
  induction xs, ys using align.induct with
  | case1 ys => rw [align, List.pairwise_map]; exact b
  | case2 xs h => rw [align, List.pairwise_map] <;> assumption
  | case3 x xs y ys lt ih =>
    rw [align, ite_eq_left lt, List.pairwise_cons]
    exact ⟨greater _ _ _ (List.pairwise_cons.mp a).1 (follows x y ys lt b),
      ih (List.pairwise_cons.mp a).2 b⟩
  | case4 x xs y ys ge lt ih =>
    rw [align, ite_eq_right ge, ite_eq_left lt, List.pairwise_cons]
    exact ⟨greater _ _ _ (follows y x xs lt a) (List.pairwise_cons.mp b).1,
      ih a (List.pairwise_cons.mp b).2⟩
  | case5 x xs y ys ge le ih =>
    rw [align, ite_eq_right ge, ite_eq_right le, List.pairwise_cons]
    refine ⟨greater _ _ _ (List.pairwise_cons.mp a).1 ?_,
      ih (List.pairwise_cons.mp a).2 (List.pairwise_cons.mp b).2⟩
    rw [show x.1 = y.1 by omega]
    exact (List.pairwise_cons.mp b).1

theorem counter16flip : Captured.change (some true) (some false) = true := by decide

theorem loss_spec (a b : Option Bool) :
    record false none a b = ContractDecisions.lostFact a b := by
  rw [(transition _ _ _).1]
  cases a <;> cases b <;> rfl

end CoreV4.AP16
