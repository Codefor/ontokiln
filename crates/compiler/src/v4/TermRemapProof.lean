import CompilerRust
import crates.compiler.src.v4.term_remap

open Aeneas Aeneas.Std ontokiln_compiler.v4

namespace TermRemap

abbrev RawQuad := Aeneas.Std.Array U32 4#usize

private def digit (q : RawQuad) (i : Nat) : U32 := q.val[i]?.getD 0#u32

private theorem digit_read (q : RawQuad) (i : Usize) (inside : i.val < 4) :
    Aeneas.Std.Array.index_usize q i = .ok (digit q i.val) := by
  have hi : i.val < q.val.length := by simpa using inside
  simp [Aeneas.Std.Array.index_usize, digit, List.getElem?_eq_getElem hi]

def Valid (q : RawQuad) (dict : Slice U32) (sentinel : U32) : Prop :=
  ∀ i : Fin 4, digit q i.val = sentinel ∨ (digit q i.val).val < dict.val.length

private theorem mapped_correct (x : U32) (mapping : Slice U32) (sentinel : U32)
    (valid : x = sentinel ∨ x.val < mapping.val.length) :
    term_remap.mapped x mapping sentinel ⦃ dst =>
      At sentinel.val (mapping.val.map UScalar.val) x.val dst.val ⦄ := by
  unfold term_remap.mapped
  split
  · rename_i equal
    subst x
    simp [At]
  · rename_i different
    have hx := valid.resolve_left different
    have ne : x.val ≠ sentinel.val := by
      simpa only [UScalar.eq_equiv] using different
    have spec := UScalar.cast_inBounds_spec .Usize x (by scalar_tac)
    apply Aeneas.Std.WP.spec_bind spec
    intro index eq
    have hidx : index.val < mapping.val.length := by simpa [eq] using hx
    apply Aeneas.Std.WP.spec_mono (Slice.index_usize_spec mapping index hidx)
    intro result he
    have no : index.val ≠ sentinel.val := by simpa only [eq] using ne
    simp [At, he, ← eq, no, List.getElem?_eq_getElem hidx]

theorem remap_quad_correct (q : RawQuad) (mapping : Slice U32) (sentinel : U32)
    (valid : Valid q mapping sentinel) :
    term_remap.remap_quad q mapping sentinel ⦃ out =>
      ∀ i : Fin 4, At sentinel.val (mapping.val.map UScalar.val)
        (digit q i.val).val (digit out i.val).val ⦄ := by
  unfold term_remap.remap_quad
  simp only [digit_read _ _ (by decide : (0#usize).val < 4),
    digit_read _ _ (by decide : (1#usize).val < 4),
    digit_read _ _ (by decide : (2#usize).val < 4),
    digit_read _ _ (by decide : (3#usize).val < 4), Aeneas.Std.bind_ok]
  apply Aeneas.Std.WP.spec_bind (mapped_correct _ _ _ (valid ⟨0, by decide⟩))
  intro a ha
  apply Aeneas.Std.WP.spec_bind (mapped_correct _ _ _ (valid ⟨1, by decide⟩))
  intro b hb
  apply Aeneas.Std.WP.spec_bind (mapped_correct _ _ _ (valid ⟨2, by decide⟩))
  intro c hc
  apply Aeneas.Std.WP.spec_bind (mapped_correct _ _ _ (valid ⟨3, by decide⟩))
  intro d hd
  rw [Aeneas.Std.WP.spec_ok]
  intro i
  obtain ⟨n, hn⟩ := i
  have each : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases each with rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- info: 'TermRemap.remap_quad_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms remap_quad_correct

/-- For each of the four positions the actual Rust output is the unique
candidate. State the dictionary lookup explicitly as well, so the result
continues to specify the exact target rather than only membership in At. -/
theorem remap_quad_exact (q : RawQuad) (mapping : Slice U32) (sentinel : U32)
    (valid : Valid q mapping sentinel) :
    term_remap.remap_quad q mapping sentinel ⦃ out =>
      ∀ i : Fin 4,
        let src := (digit q i.val).val
        let dst := (digit out i.val).val
        let dict := mapping.val.map UScalar.val
        (if src = sentinel.val then some sentinel.val else dict[src]?) = some dst ∧
        ∀ candidate, At sentinel.val dict src candidate ↔ candidate = dst ⦄ := by
  apply Aeneas.Std.WP.spec_mono (remap_quad_correct q mapping sentinel valid)
  intro out ok i
  have correct := ok i
  dsimp only
  by_cases h : (digit q i.val).val = sentinel.val
  · simp [At, h] at correct
    simp [At, h, correct]
  · simp only [At, ite_eq_right h] at correct ⊢
    exact ⟨correct, fun candidate => by rw [correct, Option.some.injEq, eq_comm]⟩

/-- Realize both branches of Valid in the same quad. No hypothesis on the
three dictionary entries or on an external adapter is needed. -/
theorem valid_witness (a b c : U32) :
    ∃ (q : RawQuad) (mapping : Slice U32),
      q.val = [4294967295#u32, 0#u32, 1#u32, 2#u32] ∧ mapping.val = [a,b,c] ∧
      Valid q mapping 4294967295#u32 := by
  refine ⟨.make 4#usize [4294967295#u32, 0#u32, 1#u32, 2#u32],
    Slice.from [a,b,c] (by simp; scalar_tac), ?_, ?_, ?_⟩
  · rfl
  · rfl
  · intro i
    obtain ⟨n, hn⟩ := i
    have each : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
    rcases each with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (show 0 < 3 by decide)
    · exact Or.inr (show 1 < 3 by decide)
    · exact Or.inr (show 2 < 3 by decide)

end TermRemap
