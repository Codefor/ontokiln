import crates.compiler.src.v4.term_remap

open TermRemap

theorem reserved_graph : At defaultGraph [7,8] 1 8 ∧ ¬At defaultGraph [7,8] 2 0 ∧
    At defaultGraph [7,8] 4294967295 4294967295 ∧ ¬At defaultGraph [7,8] 4294967295 0 := by
  simp [At, defaultGraph]
