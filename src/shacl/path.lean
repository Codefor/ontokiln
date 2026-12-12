import Std

/-! A path is evaluated against a graph one node at a time. The recursion
    budget also bounds cyclic paths. Siblings share a depth, not a fuel pool. -/
namespace ShapePath

inductive Op where
  | inverse | star | plus | optional | alternative | sequence

def format (op : Op) (children : List String) : String :=
  let bracket (sep : String) := "(" ++ String.intercalate sep children ++ ")"
  match op with
  | .inverse => "^" ++ bracket ""
  | .star => bracket "" ++ "*"
  | .plus => bracket "" ++ "+"
  | .optional => bracket "" ++ "?"
  | .alternative => bracket "|"
  | .sequence => bracket "/"

inductive Node (T : Type) where
  | iri
  | apply (op : Op) (children : List T)

variable {T E : Type}

def traverse (f : T → Except E String) : List T → Except E (List String)
  | [] => .ok []
  | t :: ts => match f t with
    | .error e => .error e
    | .ok s => (traverse f ts).map (s :: ·)

def render (get : T → Except E (Node T)) (text : T → String) (limit : E) :
    Nat → T → Except E String
  | 0, _ => .error limit
  | fuel + 1, t => match get t with
    | .error e => .error e
    | .ok .iri => .ok (text t)
    | .ok (.apply op children) =>
      (traverse (render get text limit fuel) children).map (format op)

end ShapePath
