import crates.compiler.src.v4.term_remap

open TermRemap

theorem reserved_graph : At defaultGraph [7,8] 1 8 ∧ ¬At defaultGraph [7,8] 2 0 ∧
    At defaultGraph [7,8] 4294967295 4294967295 ∧ ¬At defaultGraph [7,8] 4294967295 0 := by
  simp [At, defaultGraph]

-- A relation that admits the right answer AND an arbitrary fallback can
-- still prove a one-way refinement. There must be at most one answer.
theorem unique_destination (sentinel src x y : Nat) (mapping : List Nat)
    (hx : At sentinel mapping src x) (hy : At sentinel mapping src y) : x = y := by
  by_cases h : src = sentinel
  · simp [At, h] at hx hy
    exact hx.trans hy.symm
  · simp [At, h] at hx hy
    exact Option.some.inj (hx.symm.trans hy)
