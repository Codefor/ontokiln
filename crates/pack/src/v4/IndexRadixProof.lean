import DecisionRust
import crates.pack.src.v4.IndexCostProof

/-! The extraction pins field selection, stable scatter, variation and buffer
swaps. Slice operations, little-endian bytes and the allocator retain the Rust
library contract. -/
namespace IndexRadix

private abbrev digit := Cost.indexByte

theorem byte_exact (key byte : Nat) :
    Captured.radixByte key byte = Cost.indexByte key byte := rfl

theorem counterbyte : Captured.radixByte 258 0 = 2 ∧ Captured.radixByte 258 1 = 1 := by
  decide

def orderedBy {α : Type} (field : α → Nat) (prior : α → α → Prop) (x y : α) :=
  field x < field y ∨ (field x = field y ∧ prior x y)

private theorem byte_lt (k a b : Nat) (lt : digit a k < digit b k) :
    a % 256 ^ (k + 1) < b % 256 ^ (k + 1) := by
  rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
  change a % 256^k + 256^k * digit a k < b % 256^k + 256^k * digit b k
  have low := Nat.mod_lt a (Nat.pow_pos (by decide : 0 < 256) (n := k))
  calc
    _ < 256^k + 256^k * digit a k := Nat.add_lt_add_right low _
    _ = 256^k * (digit a k + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    _ ≤ 256^k * digit b k := Nat.mul_le_mul_left _ lt
    _ ≤ _ := Nat.le_add_left _ _

private theorem tied_byte {α : Type} (field : α → Nat) (prior : α → α → Prop)
    (k : Nat) (a b : α)
    (older : orderedBy (fun a => field a % 256^k) prior a b)
    (equal : digit (field a) k = digit (field b) k) :
    orderedBy (fun a => field a % 256^(k+1)) prior a b := by
  unfold orderedBy at *
  dsimp only at *

  rw [Nat.mod_pow_succ, Nat.mod_pow_succ]
  change field a % 256^k + 256^k * digit (field a) k <
      field b % 256^k + 256^k * digit (field b) k ∨
    (field a % 256^k + 256^k * digit (field a) k =
      field b % 256^k + 256^k * digit (field b) k ∧ prior a b)
  rw [equal]
  rcases older with less | ⟨same, before⟩
  · exact Or.inl (Nat.add_lt_add_right less _)
  · exact Or.inr ⟨congrArg (fun j => j + 256^k * digit (field b) k) same, before⟩

private theorem digit_or (a b byte : Nat) :
    digit (a ||| b) byte = digit a byte ||| digit b byte := by
  simp only [digit, Cost.indexByte]
  have shift : 256^byte = 2^(8*byte) := by rw [Nat.pow_mul]
  rw [shift, Nat.or_div_two_pow]
  exact Nat.or_mod_two_pow (n := 8)

private theorem digit_xor (a b byte : Nat) :
    digit (a ^^^ b) byte = digit a byte ^^^ digit b byte := by
  simp only [digit, Cost.indexByte]
  have shift : 256^byte = 2^(8*byte) := by rw [Nat.pow_mul]
  rw [shift, Nat.xor_div_two_pow]
  exact Nat.xor_mod_two_pow (n := 8)

private theorem variation_covers (keys : List Nat) (first initial byte : Nat)
    (fixed : digit (keys.foldl (fun mask key => mask ||| (first ^^^ key)) initial) byte = 0) :
    digit initial byte = 0 ∧ ∀ key ∈ keys, digit key byte = digit first byte := by
  induction keys generalizing initial with
  | nil => exact ⟨fixed, by simp⟩
  | cons a keys ih =>
    obtain ⟨prev, later⟩ := ih (initial ||| (first ^^^ a)) fixed
    rw [digit_or, digit_xor, Nat.or_eq_zero_iff] at prev
    have same : digit a byte = digit first byte := by
      calc
        _ = digit first byte ^^^ (digit first byte ^^^ digit a byte) := by
          rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
        _ = _ := by rw [prev.2, Nat.xor_zero]
    refine ⟨prev.1, ?_⟩
    intro key mem
    rcases List.mem_cons.mp mem with rfl | h
    · exact same
    · exact later key h

theorem skip_sound (keys : List Nat) (first byte : Nat)
    (fixed : Cost.indexByte (Captured.radixVariation first keys) byte = 0) :
    ∀ key ∈ keys, Cost.indexByte key byte = Cost.indexByte first byte :=
  (variation_covers keys first 0 byte fixed).2

def passes {α : Type} (field : α → Nat) (variation : Nat) : Nat → List α → List α
  | 0, xs => xs
  | n + 1, xs =>
    let prior := passes field variation n xs
    if Cost.indexByte variation n = 0 then prior
    else Cost.distribute (fun x => Captured.radixByte (field x) n) 256 prior

theorem prefix_order {α : Type} (field : α → Nat) (old : α → α → Prop)
    (xs : List α) (first n : Nat) (prior : xs.Pairwise old) :
    let sorted := passes field (Captured.radixVariation first (xs.map field)) n xs
    sorted.Perm xs ∧ sorted.Pairwise (orderedBy (fun x => field x % 256^n) old) := by
  induction n with
  | zero =>
    exact ⟨List.Perm.refl _, prior.imp (fun h => Or.inr ⟨by simp [Nat.mod_one], h⟩)⟩
  | succ n ih =>
    dsimp only [passes]
    split
    next off =>
      refine ⟨ih.1, ih.2.imp_of_mem ?_⟩
      intro a b ha hb earlier
      have aIn := List.mem_map_of_mem (f := field) (ih.1.subset ha)
      have bIn := List.mem_map_of_mem (f := field) (ih.1.subset hb)
      exact tied_byte field old n a b earlier
        ((skip_sound _ _ _ off _ aIn).trans (skip_sound _ _ _ off _ bIn).symm)
    next _ =>
      simp only [byte_exact]
      constructor
      · exact (Cost.Index.permutation _ _ _
          (fun x _ => Nat.mod_lt _ (by decide))).trans ih.1
      · apply Cost.Index.ordered _ _ _ ih.2
        · exact tied_byte field old n
        · intro a b less
          exact Or.inl (byte_lt n (field a) (field b) less)

theorem full_order {α : Type} (field : α → Nat) (old : α → α → Prop)
    (xs : List α) (first : Nat) (prior : xs.Pairwise old)
    (fits : ∀ x ∈ xs, field x < 2^32) :
    let sorted := passes field (Captured.radixVariation first (xs.map field)) 4 xs
    sorted.Perm xs ∧ sorted.Pairwise (orderedBy field old) := by
  have result := prefix_order field old xs first 4 prior
  refine ⟨result.1, result.2.imp_of_mem ?_⟩
  intro a b ha hb h
  unfold orderedBy at *
  dsimp only at h
  have aFits := Nat.mod_eq_of_lt (fits a (result.1.subset ha))
  have bFits := Nat.mod_eq_of_lt (fits b (result.1.subset hb))
  have width : 256^4 = 2^32 := by decide
  rw [width, aFits, bFits] at h
  exact h

theorem osp_order {α : Type} (row : α → Cost.QuadKey) (a b : α)
    (ordered : orderedBy ((·.o) ∘ row) (fun x y => Cost.spo (row x) (row y)) a b) :
    Cost.osp (row a) (row b) := by
  unfold orderedBy Cost.spo Cost.osp Cost.before at *
  dsimp only [Function.comp_apply] at ordered
  omega

theorem pos_order {α : Type} (row : α → Cost.QuadKey) (a b : α)
    (ordered : orderedBy ((·.p) ∘ row) (fun x y => Cost.osp (row x) (row y)) a b) :
    Cost.pos (row a) (row b) := by
  unfold orderedBy Cost.osp Cost.pos Cost.before at *
  dsimp only [Function.comp_apply] at ordered
  omega

theorem compact_order {α : Type} (field : α → Nat) (old : α → α → Prop)
    (xs : List α) (lower span : Nat) (prior : xs.Pairwise old)
    (fits : ∀ x ∈ xs, lower ≤ field x ∧ field x - lower < span) :
    let sorted := Cost.distribute (fun x => field x - lower) span xs
    sorted.Perm xs ∧ sorted.Pairwise (orderedBy field old) := by
  let digit := fun x => field x - lower
  have perm := Cost.Index.permutation digit xs span (fun x h => (fits x h).2)
  refine ⟨perm, ?_⟩
  -- Include membership in the old relation to recover the lower bound on ties.
  have restricted : xs.Pairwise (fun a b => a ∈ xs ∧ b ∈ xs ∧ old a b) :=
    prior.imp_of_mem (fun ha hb h => ⟨ha, hb, h⟩)
  apply Cost.Index.ordered digit xs span restricted
  · intro a b ⟨ha, hb, earlier⟩ equal
    have aLo := (fits a ha).1
    have bLo := (fits b hb).1
    exact Or.inr ⟨by dsimp [digit] at equal; omega, earlier⟩
  · intro a b less
    exact Or.inl (by dsimp [digit] at less; omega)

theorem final_buffer (n : Nat) (positive : 0 < n) :
    (Captured.radixInOutput n ^^ ((n - 1) % 2 != 0)) = true := by
  unfold Captured.radixInOutput
  by_cases odd : n % 2 = 0
  · have before : (n - 1) % 2 = 1 := by omega
    simp [odd, before]
  · have before : (n - 1) % 2 = 0 := by omega
    have after : n % 2 = 1 := by omega
    simp [after, before]

theorem cursor_span (distance rows : Nat) :
    Captured.radixCompactSpan distance rows = Cost.indexSpanFits distance rows := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.radixCompactSpan, Cost.indexSpanFits]
  omega

theorem counterspan :
    Captured.radixCompactSpan 256 1028 = true ∧
    Captured.radixCompactSpan 256 1027 = false := by decide

end IndexRadix
