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

namespace ShapePath

/-- The cache belongs to one immutable Shapes graph. An entry can say
that the shape has no path. A miss still prepares the shape at its first
visit and can return the original error. -/
def readPlan {P E : Type} (entry : Option (Option P))
    (prepare : Unit → Except E (Option P)) : Except E (Option P) :=
  match entry with
  | some plan => .ok plan
  | none => prepare ()

-- The first empty complex result checks the path. Nonempty results
-- must not evaluate the fallback, even when the check could fail.
def readNullable {E : Type} (empty : Bool) (entry : Option Bool)
    (resolve : Unit → Except E Bool) : Except E Bool :=
  if empty then
    match entry with
    | some nullable => .ok nullable
    | none => resolve ()
  else .ok false

theorem readPlan_exact {P E : Type} (entry : Option (Option P))
    (prepare : Unit → Except E (Option P))
    (sound : ∀ plan, entry = some plan → prepare () = .ok plan) :
    readPlan entry prepare = prepare () := by
  cases entry with
  | none => rfl
  | some plan => exact (sound plan rfl).symm

theorem readNullable_exact {E : Type} (empty : Bool) (entry : Option Bool)
    (resolve : Unit → Except E Bool)
    (sound : ∀ nullable, entry = some nullable → resolve () = .ok nullable) :
    readNullable empty entry resolve = (if empty then resolve () else .ok false) := by
  cases empty with
  | false => rfl
  | true =>
    cases entry with
    | none => rfl
    | some nullable => exact (sound nullable rfl).symm

end ShapePath

namespace ShapePath

/-- Prefer a direct predicate, then a unary path in RDF vocabulary order,
then an alternative list, otherwise the sequence rooted at the path. -/
def resolve {T E : Type} (iri : T → Bool) (first : T → String → Option T)
    (readList : T → Except E (List T)) (t : T) : Except E (Node T) :=
  if iri t then .ok .iri
  else if let some x := first t "inversePath" then .ok (.apply .inverse [x])
  else if let some x := first t "zeroOrMorePath" then .ok (.apply .star [x])
  else if let some x := first t "oneOrMorePath" then .ok (.apply .plus [x])
  else if let some x := first t "zeroOrOnePath" then .ok (.apply .optional [x])
  else if let some x := first t "alternativePath" then (readList x).map (.apply .alternative)
  else (readList t).map (.apply .sequence)

end ShapePath
