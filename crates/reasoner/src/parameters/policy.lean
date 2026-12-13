import Std

/-! A marker is syntax only in the original query. Values provided by the
    caller are data, even when their spelling resembles a parameter IRI. -/
namespace Parameters

inductive Slot where
  | term | subject | iri

def accepts (s : Slot) (literal : Bool) : Prop :=
  literal = false ∨ s = .term

def tableValid (width distinct : Nat) (unique : Bool) (widths : List Nat) : Prop :=
  0 < width ∧ distinct = width ∧ unique = true ∧ ∀ n ∈ widths, n = width

def bindValues {D T E : Type} (empty : D → Bool) (parse : T → Except E D)
    (replace : D → Except E D) (conflict : E) (slot : D) : Option T → Except E D
  | none => replace slot
  | some t => if empty slot then parse t else .error conflict

end Parameters
