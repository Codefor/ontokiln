import Std

/-! A body atom is dynamic when a rule head can agree with it on every
coordinate fixed on both sides. Bucket membership uses the predicate only;
the four-coordinate check remains the authority. -/
namespace RuleDependencies

structure Atom where
  graph : Option Nat
  subject : Option Nat
  predicate : Option Nat
  object : Option Nat

def compatible (head body : Option Nat) : Bool :=
  match head, body with
  | some a, some b => a == b
  | _, _ => true

def couldFeed (head body : Atom) : Bool :=
  compatible head.graph body.graph && compatible head.subject body.subject &&
  compatible head.predicate body.predicate && compatible head.object body.object

def candidates (heads : List Atom) (body : Atom) : List Atom :=
  heads.filter (fun head => compatible head.predicate body.predicate)

theorem bucket_live (head body : Atom) (yes : couldFeed head body = true) :
    compatible head.predicate body.predicate = true := by
  simpa only [couldFeed, Bool.and_eq_true] using (by
    unfold couldFeed at yes
    simp only [Bool.and_eq_true] at yes
    exact yes.1.2)

theorem dynamic_exact (heads : List Atom) (body : Atom) :
    (candidates heads body).any (fun head => couldFeed head body) =
      heads.any (fun head => couldFeed head body) := by
  induction heads with
  | nil => rfl
  | cons head rest ih =>
    cases hp : compatible head.predicate body.predicate with
    | true => simp [candidates, hp, ← ih]
    | false =>
      have hn : couldFeed head body = false := by
        cases h : couldFeed head body <;> simp_all [bucket_live]
      simpa [candidates, hp, hn] using ih

end RuleDependencies

namespace RuleDependencies

def cachedWidth {K : Type} [DecidableEq K] (cache : Option (K × Nat))
    (measure : K → Nat) (key : K) : Nat :=
  match cache with
  | none => measure key
  | some (previous, width) => if previous = key then width else measure key

theorem cachedWidth_exact {K : Type} [DecidableEq K] (cache : Option (K × Nat))
    (measure : K → Nat) (key : K)
    (sound : ∀ k width, cache = some (k, width) → width = measure k) :
    cachedWidth cache measure key = measure key := by
  cases cache with
  | none => rfl
  | some pair =>
    rcases pair with ⟨previous, width⟩
    by_cases same : previous = key
    · subst previous
      simp [cachedWidth, sound key width rfl]
    · simp [cachedWidth, same]

end RuleDependencies
