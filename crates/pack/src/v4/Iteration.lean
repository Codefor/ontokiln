import Std

/-! A successful finite read ends with a separate observation of exhaustion.
A pause after n rows must leave exactly the suffix, without probing for an
(n+1)st row. Neither a failure nor a missing step counts as exhaustion. -/
namespace Iteration

variable {S X : Type} (step : S → Option X → S → Prop)

def Emits (s : S) : List X → Prop
  | [] => ∃ t, step s none t
  | x :: xs => ∃ t, step s (some x) t ∧ Emits t xs

def Pause (s : S) : List X → S → Prop
  | [], t => t = s
  | x :: xs, t => ∃ u, step s (some x) u ∧ Pause u xs t

theorem split (s : S) (xs ys : List X) :
    Emits step s (xs ++ ys) ↔ ∃ t, Pause step s xs t ∧ Emits step t ys := by
  induction xs generalizing s with
  | nil => simp [Pause]
  | cons x xs ih =>
    simp only [List.cons_append, Emits, Pause, ih]
    constructor
    · rintro ⟨u, h, t, p, r⟩
      exact ⟨t, ⟨u, h, p⟩, r⟩
    · rintro ⟨t, ⟨u, h, p⟩, r⟩
      exact ⟨u, h, t, p, r⟩

theorem resume {s : S} {xs : List X} (trace : Emits step s xs) (n : Nat) :
    ∃ t, Pause step s (xs.take n) t ∧ Emits step t (xs.drop n) :=
  (split step s _ _).mp (by simpa)

end Iteration
