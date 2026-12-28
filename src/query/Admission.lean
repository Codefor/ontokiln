import Std

/-! Admission observes the actual parsed query before execution. For the
same input the parser is deterministic; type, dataset and token checks are
supplied by the existing admission rules. -/
namespace QueryAdmission

def admitted {Text Query Error : Type} (parse : Text → Except Error Query)
    (check : Text → Query → Except Error Unit) (text : Text) : Except Error Query := do
  let query ← parse text
  check text query
  return query

def reparse {Text Query Error : Type} (parse : Text → Except Error Query)
    (check : Text → Query → Except Error Unit) (text : Text) : Except Error Query := do
  let _ ← admitted parse check text
  parse text

theorem identical_admission {Text Query Error : Type} (parse : Text → Except Error Query)
    (check : Text → Query → Except Error Unit) (text : Text) :
    admitted parse check text = reparse parse check text := by
  cases parsed : parse text with
  | error why => simp [admitted, reparse, parsed, Bind.bind, Except.bind]
  | ok query =>
    cases checked : check text query <;>
      simp [admitted, reparse, parsed, checked, Bind.bind, Except.bind, Pure.pure, Except.pure]

end QueryAdmission
