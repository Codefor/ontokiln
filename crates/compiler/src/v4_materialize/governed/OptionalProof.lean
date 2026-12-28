import DecisionRust
import src.engine.Cost

/-! K18. A terminal counter includes *every* complete extension, even if
DISTINCT or OFFSET later hides it. The continuation of a completed right
operand can itself be a chain of optional groups. Each such suffix yields
at least one terminal per compatible binding. A failed or stopped operand
does not reach the fallback. Counter placement and control flow require
separate extraction checks. -/
namespace Cost.Optional

theorem counterouter : Captured.leftFallback 5 5 = true := by decide
theorem counterfloor : Captured.needsFloor 4 0 = true := by decide

def extend (prior probe : Nat) (xs : List Nat) :=
  if Captured.leftFallback prior (prior + xs.length) then [probe] else xs

def extent (incoming joined : Nat) :=
  if Captured.needsFloor incoming joined then incoming else joined

theorem complete (prior probe : Nat) (xs : List Nat) :
    extend prior probe xs = leftBag probe xs := by
  cases xs <;> simp [extend, Captured.leftFallback, leftBag]

theorem fallback (prior terminals : Nat) :
    Captured.leftFallback prior (prior + terminals) ↔ terminals = 0 := by
  simp [Captured.leftFallback]

theorem nonempty (prior probe : Nat) (xs : List Nat) :
    1 ≤ (extend prior probe xs).length := by
  rw [complete]
  cases xs <;> simp [leftBag]

theorem envelope (parents width : Nat) :
    extent parents (parents * width) = leftCeiling parents width := by
  unfold extent leftCeiling
  simp only [Captured.needsFloor, decide_eq_true_eq]
  cases width with
  | zero => simp; omega
  | succ n =>
    have h : 1 ≤ n.succ := by omega
    rw [Nat.max_eq_right h, Nat.mul_succ]
    split <;> omega

theorem bagBound (prior probe width : Nat) (bags : List (List Nat))
    (bounded : ∀ xs ∈ bags, xs.length ≤ width) :
    (bags.flatMap (extend prior probe)).length ≤ extent bags.length (bags.length * width) := by
  rw [envelope]
  unfold leftCeiling
  induction bags with
  | nil => simp
  | cons xs rest ih =>
    have tailBound := ih (fun ys h => bounded ys (List.mem_cons_of_mem _ h))
    have front : (extend prior probe xs).length ≤ max 1 width := by
      have lim := bounded xs (by simp)
      rw [complete]
      unfold leftBag
      split
      · simp; omega
      · omega
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- The terminal quote counts matching right rows and one fallback for
each empty right operand. The maximum of the two batch sizes loses the
fallback when the same batch also contains fanout. -/
theorem exact_terminal_count (left : Nat) (groups : List (List Nat)) :
    (groups.flatMap (leftBag left)).length =
      (groups.map List.length).sum + (groups.filter List.isEmpty).length := by
  induction groups with
  | nil => rfl
  | cons group rest ih =>
    cases group <;> simp [leftBag, ih] <;> omega

theorem observed_terminal_count (left : Nat) (groups : List (List Nat)) :
    Captured.optionalTerminalRows
      ((groups.map List.length).sum) (groups.filter List.isEmpty).length =
      (groups.flatMap (leftBag left)).length := by
  rw [exact_terminal_count]
  rfl

theorem counter_observed_terminal_count :
    Captured.optionalTerminalRows 201 997 = 1198 := by decide

theorem observation_degree_fits (width : Nat) (cap : width ≤ 8192) :
    width < 2 ^ 16 - 1 := by omega

theorem counter_exact_terminal_count :
    ([[], [1, 2]] : List (List Nat)).flatMap (leftBag 0) = [0, 1, 2] := by decide

end Cost.Optional
