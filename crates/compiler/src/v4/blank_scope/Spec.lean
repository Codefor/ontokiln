import Std

/-! A document-scoped blank label contains two decimal numbers separated by
a non-digit. Interpreting a byte sequence as a number is independent of how
Rust computes the sequence of digits. -/

namespace BlankScope

def digit (b : Nat) : Prop := 48 ≤ b ∧ b ≤ 57

def decode (bytes : List Nat) : Nat :=
  bytes.foldl (fun number b => number * 10 + (b - 48)) 0

structure Decimal (number : Nat) (bytes : List Nat) : Prop where
  notEmpty : bytes ≠ []
  digits : ∀ b ∈ bytes, digit b
  correct : decode bytes = number

def Label (document ordinal : Nat) (bytes : List Nat) : Prop :=
  ∃ left right, Decimal document left ∧ Decimal ordinal right ∧
    bytes = 102 :: (left ++ 110 :: right)

theorem decode_append (bytes : List Nat) (b : Nat) :
    decode (bytes ++ [b]) = decode bytes * 10 + (b - 48) := by
  simp [decode, List.foldl_append]

private theorem split_at_separator (a b c d : List Nat)
    (left : ∀ x ∈ a, digit x) (right : ∀ x ∈ b, digit x)
    (same : a ++ 110 :: c = b ++ 110 :: d) : a = b ∧ c = d := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact ⟨rfl, (List.cons.inj same).2⟩
    | cons x rest =>
      have hd : 110 = x := (List.cons.inj same).1
      have hx := right x List.mem_cons_self
      subst x
      simp [digit] at hx
  | cons x tail ih =>
    cases b with
    | nil =>
      have hd : x = 110 := (List.cons.inj same).1
      have hx := left x List.mem_cons_self
      subst x
      simp [digit] at hx
    | cons y rest =>
      obtain ⟨heq, tails⟩ := List.cons.inj same
      obtain ⟨front, suffix⟩ := ih rest (fun k h => left k (List.mem_cons_of_mem _ h))
        (fun k h => right k (List.mem_cons_of_mem _ h)) tails
      exact ⟨by rw [heq, front], suffix⟩

theorem label_injective {doc doc' slot slot' : Nat} {bytes : List Nat}
    (first : Label doc slot bytes) (second : Label doc' slot' bytes) : doc = doc' ∧ slot = slot' := by
  obtain ⟨a, b, aOk, bOk, first⟩ := first
  obtain ⟨c, d, cOk, dOk, second⟩ := second
  obtain ⟨left, right⟩ := split_at_separator a c b d aOk.digits cOk.digits (List.cons.inj (first.symm.trans second)).2
  exact ⟨aOk.correct.symm.trans (left ▸ cOk.correct), bOk.correct.symm.trans (right ▸ dOk.correct)⟩

/-- Disjoint source-ordinal ranges, including a prepared snapshot followed
by its supplement, cannot name the same blank node. -/
theorem ranges_separate {offset count later i j firstSlot secondSlot : Nat}
    {first second : List Nat} (fits : i < count) (disjoint : offset + count ≤ later)
    (earlier : Label (offset + i) firstSlot first) (afterward : Label (later + j) secondSlot second) :
    first ≠ second := by
  intro eq
  rw [← eq] at afterward
  have same := (label_injective earlier afterward).1
  omega

/-- info: 'BlankScope.label_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms label_injective

/-- info: 'BlankScope.ranges_separate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ranges_separate

end BlankScope
