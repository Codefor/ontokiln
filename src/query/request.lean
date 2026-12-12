import Std

namespace Request

inductive Mode where
  | publicQuery | selectOnly | derived
  deriving DecidableEq

inductive Kind where
  | select | ask | construct | describe
  deriving DecidableEq

def accepted (mode : Mode) (kind : Kind) (dataset : Bool) : Prop :=
  dataset = false ∧ (kind = .select ∨ (mode = .publicQuery ∧ kind = .ask) ∨
    (mode = .derived ∧ kind = .construct))

def localTokens {T : Type} (keyword qualified : T → Bool) (tokens : List T) : Prop :=
  ∀ t ∈ tokens, keyword t = true → qualified t = true

/-- Preserve solution order, duplicate rows and unbound variables. A bad
    JSON row is an error, so the caller must not expose the partial output. -/
def project {R E : Type} (restrict : R → Except E R) : List R → Except E (List R)
  | [] => .ok []
  | row :: rows => do
    let r ← restrict row
    let tail ← project restrict rows
    return r :: tail

end Request
