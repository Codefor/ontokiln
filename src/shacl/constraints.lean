import Std

namespace Constraints

inductive Logical where
  | any | all | exactlyOne | none

def satisfied (k : Logical) (n passed : Nat) : Prop :=
  match k with
  | .any => 0 < passed
  | .all => passed = n
  | .exactlyOne => passed = 1
  | .none => passed = 0

def within (minBound : Bool) (count bound : Nat) : Prop :=
  if minBound then bound ≤ count else count ≤ bound

inductive Form where
  | ask | select

def declaration (ask selectCount : Nat) : Option Form :=
  if ask = 1 ∧ selectCount = 0 then some .ask
  else if ask = 0 ∧ selectCount = 1 then some .select
  else none

def violation : Form → Option Bool → Nat → Option Bool
  | .ask, some b, _ => some (!b)
  | .select, none, n => some (decide (0 < n))
  | _, _, _ => none

/-- Each child can consume request state and fail. For sibling exclusion,
    stop at the first match. Logical lists evaluate every member. -/
def tally {S T E : Type} (evaluate : S → T → Except E Bool × S)
    (first : Bool) (s : S) : List T → Except E Nat
  | [] => .ok 0
  | t :: ts =>
    match evaluate s t with
    | (.error e, _) => .error e
    | (.ok false, next) => tally evaluate first next ts
    | (.ok true, next) =>
      if first then .ok 1 else (tally evaluate first next ts).map Nat.succ

end Constraints
