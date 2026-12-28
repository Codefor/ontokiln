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

/-- Each child can consume request state and fail. The optional early
    exit is only valid when later errors cannot affect the answer.
    Qualified counts and logical lists must visit all members. -/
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

namespace Constraints

def native {R E T : Type} (closed components properties : Bool) (call : T → Except E (List R))
    (focus : T) : Except E (List R) :=
  if closed || components || properties then call focus else .ok []

def direct {T R E : Type} (selectRows : T → T → Except E Nat)
    (query focus : T) (report : R) : Except E (List R) :=
  (selectRows query focus).map (fun n => List.replicate n report)

def scope {B T : Type} (set : B → String → T → B) (b : B) (focus shape : T) : B :=
  set (set b "this" focus) "currentShape" shape

/-- A custom validator emits at most one row per value, unlike a direct
SELECT constraint. Distinguish a false ASK from a malformed result. -/
def check {B T R E : Type} (set : B → String → T → B)
    (query : T → B → Except E (Option Bool × Nat))
    (invalid : Form → E) (report : T → T → R) (b : B)
    (form : Form) (text component value : T) : Except E (Option R) × B :=
  let env := set b "value" value
  let verdict := do
    let (boolean, rows) ← query text env
    match violation form boolean rows with
    | none => throw (invalid form)
    | some true => pure (some (report component value))
    | some false => pure none
  (verdict, env)

end Constraints

namespace Constraints

/-- One declared parameter multiplies prior bindings by all observed RDF
values. Check the resource limit before inserting a new map entry. -/
def assign {B T E : Type} (insert : B → T → Except E B) (limit : Nat) (overflow : E)
    (acc : List B) : List (B × T) → Except E (List B)
  | [] => .ok acc
  | (b,t) :: rest => if limit ≤ acc.length then .error overflow else
    match insert b t with
    | .error e => .error e
    | .ok next => assign insert limit overflow (acc ++ [next]) rest

def product {B T E : Type} (insert : B → T → Except E B) (limit : Nat) (overflow : E)
    (rows : List B) (ts : List T) : Except E (List B) :=
  assign insert limit overflow [] (rows.flatMap (fun b => ts.map (b, ·)))

end Constraints

namespace Constraints

/-- A direct SELECT yields one report per solution before final report
deduplication. A failure anywhere invalidates the entire batch. -/
def solutions {T R E : Type} (failed : T → Bool) (render : T → R) (error : E)
    (rows : List T) : Except E (List R) :=
  if rows.any failed then .error error else .ok (rows.map render)

end Constraints

namespace Constraints

/-- A native schema receives the original RDF predicate unless its exact
IRI is handled by target discovery or delegated validation. -/
def nativePredicate (iri : String → String) (targets delegated : List String)
    (predicate : String) : Bool :=
  !(((targets.map iri) ++ (delegated.map iri)).any (predicate == ·))

theorem nativePredicate_exact (iri : String → String) (targets delegated : List String)
    (predicate : String) :
    nativePredicate iri targets delegated predicate =
      (!(targets.any (fun name => predicate == iri name) ||
        delegated.any (fun name => predicate == iri name))) := by
  simp [nativePredicate, List.any_map, Function.comp_def]

end Constraints

namespace Constraints

def customRows {C R E : Type} (bindings : C → Except E Bool)
    (validate : C → Except E (List R)) : List C → Except E (List R)
  | [] => .ok []
  | component :: remaining =>
    match bindings component with
    | .error error => .error error
    | .ok false => customRows bindings validate remaining
    | .ok true =>
      match validate component with
      | .error error => .error error
      | .ok rows => (customRows bindings validate remaining).map (rows ++ ·)

/-- A shape is inactive only after every declaration returns no bindings.
The scan and its first error still occur when that fact is unavailable. -/
def replayCustom {C R E : Type} (inactive : Bool) (bindings : C → Except E Bool)
    (validate : C → Except E (List R)) (components : List C) : Except E (List R) :=
  if inactive then .ok [] else customRows bindings validate components

theorem replayCustom_exact {C R E : Type} (inactive : Bool) (bindings : C → Except E Bool)
    (validate : C → Except E (List R)) (components : List C)
    (sound : inactive = true → ∀ c ∈ components, bindings c = .ok false) :
    replayCustom inactive bindings validate components = customRows bindings validate components := by
  cases inactive with
  | false => rfl
  | true =>
    have skip (cs : List C) (absent : ∀ c ∈ cs, bindings c = .ok false) :
        customRows bindings validate cs = .ok [] := by
      induction cs with
      | nil => rfl
      | cons head tail ih =>
        rw [customRows, absent head List.mem_cons_self]
        exact ih (fun c hc => absent c (List.mem_cons_of_mem _ hc))
    exact (skip components (sound rfl)).symm

end Constraints
