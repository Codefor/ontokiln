import DecisionRust
import src.engine.Cost

/-! The captured one-bucket route visits the latest head first. After one
descent, a greater key can skip the newer run and search the original run
in place. Keys are ranks of validated packed GSPO quads. The capture fixes
the slab indexing, visit charge and append order. -/
namespace Cost.HeadRuns

theorem counterheadprefix :
    (Captured.headPrefixSearch id 40 32 0 64).1 = true ∧
    (Captured.headPrefixSearch id 64 32 0 64).1 = false := by decide

theorem search (keys : Nat → Nat) (target fuel endAt low high : Nat)
    (ordered : ∀ i j, i ≤ j → j < endAt → keys i ≤ keys j)
    (inside : high ≤ endAt) (bounded : high - low < 2^fuel) :
    let result := Captured.headPrefixSearch keys target fuel low high
    (result.1 = true ↔ ∃ i, low ≤ i ∧ i < high ∧ keys i = target) ∧
      result.2 ≤ fuel := by
  induction fuel generalizing low high with
  | zero =>
    have none : ¬ ∃ i, low ≤ i ∧ i < high ∧ keys i = target := by
      simp at bounded
      rintro ⟨_, _, _, _⟩
      omega
    simp [Captured.headPrefixSearch, none]
  | succ fuel ih =>
    by_cases active : low < high
    · let mid := low + (high - low) / 2
      have loMid : low ≤ mid := by dsimp [mid]; omega
      have midHi : mid < high := by dsimp [mid]; omega
      have half : high - low < 2^fuel * 2 := by simpa [Nat.pow_succ] using bounded
      have branches :
          Captured.headPrefixSearch keys target (fuel + 1) low high =
            if keys mid = target then (true, 1) else
              let chosen := if keys mid < target then
                Captured.headPrefixSearch keys target fuel (mid + 1) high
                else Captured.headPrefixSearch keys target fuel low mid
              (chosen.1, chosen.2 + 1) := by
        simp [Captured.headPrefixSearch, Captured.headPrefixHit, Captured.headPrefixRight, active, mid]
      dsimp only
      rw [branches]
      by_cases same : keys mid = target
      · rw [ite_eq_left same]
        exact ⟨⟨fun _ => ⟨mid, loMid, midHi, same⟩, fun _ => rfl⟩, by omega⟩
      · rw [ite_eq_right same]
        by_cases smaller : keys mid < target
        · rw [ite_eq_left smaller]
          have remaining : high - (mid + 1) < 2^fuel := by dsimp [mid]; omega
          obtain ⟨found, steps⟩ := ih (mid + 1) high inside remaining
          refine ⟨?_, Nat.succ_le_succ steps⟩
          change (Captured.headPrefixSearch keys target fuel (mid + 1) high).1 = true ↔ _
          rw [found]
          constructor
          · rintro ⟨i, left, right, eq⟩
            exact ⟨i, by omega, right, eq⟩
          · rintro ⟨i, _, right, eq⟩
            refine ⟨i, ?_, right, eq⟩
            by_cases before : i ≤ mid
            · have sorted := ordered i mid before (by omega)
              omega
            · omega
        · rw [ite_eq_right smaller]
          have remaining : mid - low < 2^fuel := by dsimp [mid]; omega
          obtain ⟨found, steps⟩ := ih low mid (by omega) remaining
          refine ⟨?_, Nat.succ_le_succ steps⟩
          change (Captured.headPrefixSearch keys target fuel low mid).1 = true ↔ _
          rw [found]
          constructor
          · rintro ⟨i, left, right, eq⟩
            exact ⟨i, left, by omega, eq⟩
          · rintro ⟨i, left, right, eq⟩
            refine ⟨i, left, ?_, eq⟩
            by_cases after : mid ≤ i
            · have sorted := ordered mid i after (by omega)
              omega
            · omega
    · have none : ¬ ∃ i, low ≤ i ∧ i < high ∧ keys i = target := by
        rintro ⟨_, _, _, _⟩
        omega
      simp [Captured.headPrefixSearch, active, none]

theorem run_extend (older : List Nat) (latest key : Nat)
    (ordered : (older ++ [latest]).Pairwise (· ≤ ·)) (next : latest ≤ key) :
    ((older ++ [latest]) ++ [key]).Pairwise (· ≤ ·) := by
  have edges := (List.pairwise_append.mp ordered).2.2
  rw [List.pairwise_append]
  refine ⟨ordered, by simp, ?_⟩
  intro a ha b hb
  rcases List.mem_append.mp ha with ha | ha
  · have le := edges a ha latest (by simp)
    simp at hb
    omega
  · simp at ha hb
    omega

theorem suffix_absent (older : List Nat) (latest target : Nat)
    (ordered : (older ++ [latest]).Pairwise (· ≤ ·)) (above : latest < target) :
    target ∉ older ++ [latest] := by
  intro mem
  rcases List.mem_append.mp mem with before | atEnd
  · have le := (List.pairwise_append.mp ordered).2.2 target before latest (by simp)
    omega
  · simp at atEnd
    omega

theorem prefix_price (keys : Nat → Nat) (target splitAt suffix : Nat)
    (ordered : ∀ i j, i ≤ j → j < splitAt → keys i ≤ keys j)
    (words : splitAt < 2^32) (route : Captured.headPrefixSavings suffix = true) :
    1 + (Captured.headPrefixSearch keys target 32 0 splitAt).2 ≤ suffix := by
  have steps := (search keys target 32 splitAt 0 splitAt ordered (Nat.le_refl _) (by simpa using words)).2
  simp [Captured.headPrefixSavings] at route
  have price := Nat.succ_le_succ steps
  omega

theorem prefix_budget_route (suffix : Nat) :
    Captured.headPrefixSavings suffix = headSearchPays suffix := rfl

end Cost.HeadRuns
