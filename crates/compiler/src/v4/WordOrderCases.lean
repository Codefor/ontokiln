import crates.compiler.src.v4.WordOrder

open WordOrder

theorem padded_key : pad 2 [97] = [97, 0] ∧ pad 2 [97, 0, 98] = [97, 0] := by decide

theorem bounded_windows : windowRows 4097 = 4096 := by decide

theorem allocation_stop : publishes true false = false ∧ publishes true true = true := by decide
