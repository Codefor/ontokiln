import DecisionRust
import src.engine.Cost

/-! K20. Test the two truth bits extracted from the fixed-stack evaluator
against an independent three-valued model. Requires correct RDF comparison,
expression lowering, stack discipline, solution events and OPTIONAL scope. -/
namespace Cost.Predicate

theorem counterboth : Captured.trueAnd true false = false := by decide
theorem countereither : Captured.falseAnd false true = true := by decide
theorem counterops : Captured.evalCharge 3 1 = 3 := by decide

def bits : Option Bool → Bool × Bool
  | none => (false, false)
  | some b => (b, !b)

def neg (a : Bool × Bool) := (a.2, a.1)

def conj (a b : Bool × Bool) :=
  (Captured.trueAnd a.1 b.1, Captured.falseAnd a.2 b.2)

theorem invert (x : Option Bool) : neg (bits x) = bits (x.map (!·)) := by
  cases x with
  | none => rfl
  | some b => cases b <;> rfl

theorem conjunction (x y : Option Bool) :
    conj (bits x) (bits y) = bits (filterAnd x y) := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl

theorem disjunction (x y : Option Bool) :
    neg (conj (neg (bits x)) (neg (bits y))) = bits (filterOr x y) := by
  rcases x with _ | (_ | _) <;> rcases y with _ | (_ | _) <;> rfl

theorem accepts (x : Option Bool) : (bits x).1 = retainFilter x := by
  cases x <;> rfl

/-- An outer rejection must never manufacture an unbound right side.
Only the predicate inside the right group runs before left fallback. -/
theorem scope (left : Nat) (right : List (Nat × Option Bool)) :
    let hits := (right.filter fun r => (bits r.2).1).map Prod.fst
    (if Captured.leftFallback 0 hits.length then [left] else hits) =
      checkedExtension left right := by
  simp only [accepts, checkedExtension, leftBag, Captured.leftFallback]
  cases (right.filter fun r => retainFilter r.2).map Prod.fst <;> rfl

theorem charge (instructions rows : Nat) :
    rows * Captured.evalCharge instructions 1 = evalCost instructions rows := by
  simp [Captured.evalCharge, evalCost, Nat.mul_comm]

theorem bounded (instructions : Nat) (h : instructions ≤ 64) :
    Captured.evalCharge instructions 1 ≤ 64 := by
  simpa [Captured.evalCharge] using h

end Cost.Predicate
