import crates.compiler.src.v4_materialize

open Materialization

-- Reverse order, two hops, an unreachable head and a cycle.
theorem two_rounds : materialize [1,2,3,4,5]
    [⟨[2],3⟩, ⟨[1],2⟩, ⟨[3],1⟩, ⟨[4],5⟩] [1,1] = some [1,2,3] := by decide

-- Independent of the scheduler, the specification must rule out both
-- under- and over-generation. Check a concrete positive instance as well.
theorem closure_witness : LeastClosure [⟨[1],2⟩] [1] [1,2] := by
  refine ⟨by simp [Within], by simp [Closed], ?_⟩
  intro facts closed seed f mem
  have one := seed 1 (by simp)
  have two := closed ⟨[1],2⟩ (by simp) (by simpa using one)
  simp at mem
  rcases mem with rfl | rfl
  · exact one
  · exact two

theorem missing_head : ¬LeastClosure [⟨[1],2⟩] [1] [1] := by
  intro h
  have required := h.2.1 ⟨[1],2⟩ (by simp) (by simp)
  simp at required

theorem fabricated_head : ¬LeastClosure [] [1] [1,2] := by
  intro h
  have invented := h.2.2 (· = 1) (by simp [Closed]) (by simp) 2 (by simp)
  contradiction
