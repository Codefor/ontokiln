import DecisionRust
import src.engine.Cost

/-! K9. The syntax projection fixes the two input walks, reset, prefix loop,
destination writes, buffers and call order. Lean checks the extracted arithmetic
and columns against stable partitioning, for arbitrary graph IDs. We assume
validated keys, slice operations, and the pre-existing comparison sort. -/
namespace Cost.Index

theorem counterdense : Captured.bucketRoute 32 4 = true := by decide
theorem countertick : Captured.bucketTick 0 = 1 := by decide
theorem counterprefix : Captured.bucketEnd 3 2 = 5 := by decide
theorem counterobject : Captured.ospColumn = 3 := by decide
theorem counterpredicate : Captured.posColumn = 2 := by decide

/-- Logical payload and loop steps of just the two distribution passes.
The comparison fallback never initializes a cursor table. -/
theorem budget (n d : Nat) :
    Captured.bucketRoute n d = useBuckets n d ∧
    (if Captured.bucketRoute n d then 4*d else 0) = cursorBytes n d ∧
    (if Captured.bucketRoute n d then 2 * (d + n + d + n) else 0) = bucketWork n d ∧
    2 * cursorBytes n d ≤ n ∧ 2 * bucketWork n d ≤ 9 * n := by
  have route : Captured.bucketRoute n d = useBuckets n d := by
    apply Bool.eq_iff_iff.mpr
    simp [Captured.bucketRoute, useBuckets]
    omega
  rw [route]
  unfold bucketWork cursorBytes useBuckets
  split <;> simp_all <;> omega

variable {α : Type} (digit : α → Nat)

/-- Pointwise view of one counter over any prefix, including its carry-in. -/
def walk (xs : List α) (k start : Nat) : Nat :=
  xs.foldl (fun v x => if digit x == k then Captured.bucketTick v else v) start

def boundary (xs : List α) : Nat → Nat
  | 0 => 0
  | k+1 => Captured.bucketEnd (boundary xs k) (walk digit xs k 0)

def cursor (xs seen : List α) (k : Nat) :=
  walk digit seen k (boundary digit xs k)

private theorem count_walk (xs : List α) (k start : Nat) :
    walk digit xs k start = start + (xs.filter (fun x => digit x == k)).length := by
  induction xs generalizing start with
  | nil => simp [walk]
  | cons a xs ih =>
    unfold walk at *
    simp only [List.foldl_cons, ih, List.filter_cons]
    split <;> simp [Captured.bucketTick, Nat.add_assoc, Nat.add_comm]

private theorem split_keys (xs : List α) (k : Nat) :
    ((xs.filter (fun x => digit x < k)) ++ (xs.filter (fun x => digit x == k))).Perm
      (xs.filter (fun x => digit x < k+1)) := by
  have parts := List.filter_append_perm (fun x => decide (digit x < k))
    (xs.filter fun x => digit x < k+1)
  rw [List.filter_filter, List.filter_filter] at parts
  have low : (fun x => decide (digit x < k) && decide (digit x < k+1)) =
      (fun x => decide (digit x < k)) := by
    funext x; apply Bool.eq_iff_iff.mpr; simp; omega
  have same : (fun x => !decide (digit x < k) && decide (digit x < k+1)) =
      (fun x => digit x == k) := by
    funext x; apply Bool.eq_iff_iff.mpr; simp; omega
  rwa [low, same] at parts

theorem exclusive (xs : List α) (k : Nat) :
    boundary digit xs k = (xs.filter (fun x => digit x < k)).length := by
  induction k with
  | zero => simp [boundary, eq_comm (a := 0)]
  | succ k ih =>
    rw [boundary, Captured.bucketEnd, ih, count_walk, Nat.zero_add,
      ← List.length_append, (split_keys digit xs k).length_eq]

private theorem perm_prefix (xs : List α) (d : Nat) :
    (distribute digit d xs).Perm (xs.filter fun x => digit x < d) := by
  induction d with
  | zero => simp [distribute]
  | succ d ih =>
    unfold distribute at *
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (ih.append_right _).trans (split_keys digit xs d)

theorem permutation (xs : List α) (d : Nat) (fits : ∀ x ∈ xs, digit x < d) :
    (distribute digit d xs).Perm xs := by
  have result := perm_prefix digit xs d
  rwa [List.filter_eq_self.mpr (by simpa using fits)] at result

/-- The prefix sum and every intermediate histogram count fit a u32
whenever the input length does. -/
theorem counters (xs : List α) (k : Nat) (small : xs.length < 2^32) :
    walk digit xs k 0 < 2^32 ∧
    Captured.bucketEnd (boundary digit xs k) (walk digit xs k 0) < 2^32 := by
  constructor
  · rw [count_walk, Nat.zero_add]
    exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) small
  · change boundary digit xs (k + 1) < 2^32
    rw [exclusive]
    exact Nat.lt_of_le_of_lt (List.length_filter_le _ _) small

/-- At any input prefix, the next write goes to the independently specified
stable position, inside the output. Incrementing it still fits in a u32. -/
theorem placement (xs seen rest : List α) (x : α) (d : Nat)
    (splitAt : xs = seen ++ x :: rest) (fits : ∀ y ∈ xs, digit y < d)
    (small : xs.length < 2^32) :
    let i := cursor digit xs seen (digit x)
    i = destination (xs.map digit) (seen.map digit) (digit x) ∧
    (distribute digit d xs)[i]? = some x ∧ i < xs.length ∧ Captured.bucketTick i < 2^32 := by
  have inside := fits x (by rw [splitAt]; simp)
  have offset : cursor digit xs seen (digit x) =
      (distribute digit (digit x) xs).length +
      (seen.filter (fun y => digit y == digit x)).length := by
    rw [cursor, count_walk, exclusive, (perm_prefix digit xs (digit x)).length_eq]
  have written : (distribute digit d xs)[cursor digit xs seen (digit x)]? = some x := by
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le inside
    rw [offset, hr, distribute, List.range_add, List.range_succ,
      List.flatMap_append, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rw [List.getElem?_append_right (by exact Nat.le_add_right _ _)]
    simp only [distribute, Nat.add_sub_cancel_left]
    rw [splitAt]
    simp [List.filter_append, List.append_assoc]
  have room := (List.getElem?_eq_some_iff.mp written).choose
  rw [(permutation digit xs d fits).length_eq] at room
  refine ⟨?_, written, room, by simp only [Captured.bucketTick]; omega⟩
  simp [cursor, count_walk, exclusive, destination, List.filter_map, Function.comp_def]

def bump (table : Nat → Nat) (k j : Nat) : Nat :=
  if j = k then Captured.bucketTick (table j) else table j

/-- Each actual cursor update advances exactly one key. The consumed
prefix is a proof witness only, never stored by the implementation. -/
theorem cursor_step (xs seen : List α) (x : α) :
    bump (cursor digit xs seen) (digit x) = cursor digit xs (seen ++ [x]) := by
  funext k
  simp [bump, cursor, walk, List.foldl_append, eq_comm (a := digit x)]

/-- Forward writes into the output slice, with a pointwise cursor table. -/
def scatter (table : Nat → Nat) (out : List α) : List α → List α
  | [] => out
  | x :: rest =>
    scatter (bump table (digit x)) (out.set (table (digit x)) x) rest

private theorem fill (xs : List α) (d : Nat) (fits : ∀ x ∈ xs, digit x < d)
    (small : xs.length < 2^32) (unique : xs.Nodup)
    (seen out todo : List α) (splitAt : xs = seen ++ todo) (size : out.length = xs.length)
    (done : ∀ (i : Nat) x, (distribute digit d xs)[i]? = some x → x ∈ seen → out[i]? = some x) :
    scatter digit (cursor digit xs seen) out todo = distribute digit d xs := by
  have perm := permutation digit xs d fits
  induction todo generalizing seen out with
  | nil =>
    simp only [List.append_nil] at splitAt
    apply List.ext_getElem?
    intro i
    rw [scatter]
    by_cases h : i < (distribute digit d xs).length
    · rw [List.getElem?_eq_getElem h]
      apply done _ _ (List.getElem?_eq_getElem h)
      rw [← splitAt]
      exact perm.subset (List.getElem_mem h)
    · rw [List.getElem?_eq_none (by rw [size, ← perm.length_eq]; omega),
          List.getElem?_eq_none (by omega)]
  | cons x rest ih =>
    rw [scatter, cursor_step]
    refine ih _ _ (by simpa using splitAt) (by simp [size]) ?_
    intro i y atY mem
    obtain ⟨_, atX, bound, _⟩ := placement digit xs seen rest x d splitAt fits small
    by_cases same : cursor digit xs seen (digit x) = i
    · subst i
      rw [List.getElem?_set_self (by omega), ← atX, atY]
    · rw [List.getElem?_set_ne same]
      rcases List.mem_append.mp mem with old | fresh
      · exact done i y atY old
      · have eq := List.mem_singleton.mp fresh
        subst y
        have nd := perm.nodup_iff.mpr unique
        exact (same ((nd.getElem?_inj (by rwa [perm.length_eq])).mp (atX.trans atY.symm))).elim

/-- All slots are overwritten even when the previous output contents are arbitrary. -/
theorem scatter_exact (xs out : List α) (d : Nat) (fits : ∀ x ∈ xs, digit x < d)
    (small : xs.length < 2^32) (unique : xs.Nodup) (size : out.length = xs.length) :
    scatter digit (boundary digit xs) out xs = distribute digit d xs :=
  fill digit xs d fits small unique [] out xs rfl size (by simp)

private theorem ordered {old new : α → α → Prop} (xs : List α) (d : Nat)
    (prior : xs.Pairwise old)
    (tie : ∀ a b, old a b → digit a = digit b → new a b)
    (different : ∀ a b, digit a < digit b → new a b) :
    (distribute digit d xs).Pairwise new := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro k _
    apply List.pairwise_filter.mpr
    apply prior.imp
    intro a b ab ha hb
    exact tie a b ab ((beq_iff_eq.mp ha).trans (beq_iff_eq.mp hb).symm)
  · apply List.pairwise_lt_range.imp
    intro i j lt a ha b hb
    apply different
    rw [beq_iff_eq.mp (List.mem_filter.mp ha).2, beq_iff_eq.mp (List.mem_filter.mp hb).2]
    exact lt

def column (n : Nat) (q : QuadKey) : Nat :=
  match n with
  | 1 => q.s
  | 2 => q.p
  | 3 => q.o
  | _ => q.g

/-- Start from the already sorted SPO row IDs. Both results are exact
permutations, strictly ordered even across graphs with identical triples. -/
theorem secondary (row : α → QuadKey) (xs left right : List α) (d : Nat)
    (prior : xs.Pairwise (fun a b => spo (row a) (row b)))
    (valid : ∀ x ∈ xs, (row x).o < d ∧ (row x).p < d)
    (unique : xs.Nodup) (small : xs.length < 2^32)
    (ls : left.length = xs.length) (rs : right.length = xs.length) :
    let objects := column Captured.ospColumn ∘ row
    let predicates := column Captured.posColumn ∘ row
    let os := scatter objects (boundary objects xs) left xs
    let ps := scatter predicates (boundary predicates os) right os
    os.Perm xs ∧ os.Pairwise (fun a b => osp (row a) (row b)) ∧
    ps.Perm xs ∧ ps.Pairwise (fun a b => pos (row a) (row b)) := by
  let objects := column Captured.ospColumn ∘ row
  let predicates := column Captured.posColumn ∘ row
  have ofit : ∀ x ∈ xs, objects x < d := fun x hx => (valid x hx).1
  let os := distribute objects d xs
  have op : os.Perm xs := permutation objects xs d ofit
  have oo : os.Pairwise (fun a b => osp (row a) (row b)) := by
    apply ordered objects xs d prior
    · intro a b h same
      change (row a).o = (row b).o at same
      unfold spo before at h
      unfold osp before
      omega
    · exact fun _ _ h => Or.inl h
  have pfit : ∀ x ∈ os, predicates x < d := fun x hx => (valid x (op.subset hx)).2
  dsimp only
  rw [scatter_exact objects xs left d ofit small unique ls,
    scatter_exact predicates os right d pfit (by rwa [op.length_eq])
      (op.nodup_iff.mpr unique) (by rw [op.length_eq, rs])]
  refine ⟨op, oo, (permutation predicates os d pfit).trans op, ?_⟩
  apply ordered predicates os d oo
  · intro a b h same
    change (row a).p = (row b).p at same
    unfold osp before at h
    unfold pos before
    omega
  · exact fun _ _ h => Or.inl h

end Cost.Index
