import src.query.Admission

namespace QueryAdmission.Cases

private def parse : Nat → Except Nat Nat
  | 0 => .error 11
  | n => .ok (n + 3)

private def check (_ query : Nat) : Except Nat Unit :=
  if query = 4 then .error 13 else .ok ()

theorem admitted_preserves_gate :
    admitted parse check 0 = .error 11 ∧ admitted parse check 1 = .error 13 ∧
    admitted parse check 2 = .ok 5 := ⟨rfl, rfl, rfl⟩

end QueryAdmission.Cases
