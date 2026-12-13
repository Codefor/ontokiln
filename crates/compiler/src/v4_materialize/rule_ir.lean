import Std

/-! Observable atom contract. A triple denotes the physical default graph,
not the union used for SPARQL. An explicit graph has no effect on the order of
the other three coordinates. The RDF codec supplies the constant's term kind. -/
namespace RuleIR

inductive Place where
  | graph | subject | predicate | object
  deriving DecidableEq, Repr

inductive Kind where
  | iri | blank | literal | other
  deriving DecidableEq, Repr

def Framed {T : Type} (physicalDefault : T) (terms : List T) (answer : Option (List T)) : Prop :=
  match terms with
  | [s, p, o] => answer = some [physicalDefault, s, p, o]
  | [g, s, p, o] => answer = some [g, s, p, o]
  | _ => answer = none

def Accepts (place : Place) (kind : Kind) : Prop :=
  (place = .predicate → kind = .iri) ∧
    ((place = .graph ∨ place = .subject) → kind = .iri ∨ kind = .blank)

theorem triple_object_only (p : Place) : Accepts p .other ↔ p = .object := by
  cases p <;> simp [Accepts]

def LexicalDefault (place : Place) : Prop := place = .graph

theorem framed_same_arity {T : Type} {d : T} {xs row : List T}
    (h : Framed d xs (some row)) :
    row.length = 4 ∧ (xs.length = 3 ∨ xs.length = 4) := by
  unfold Framed at h
  split at h <;> simp_all
  all_goals simp

theorem admitted_predicate_is_iri {kind : Kind} (h : Accepts .predicate kind) : kind = .iri :=
  h.1 rfl

end RuleIR

namespace RuleIR

/- A stateful pass can use the identifiers already accepted. The successful
   prefix is observable only if every remaining input succeeds. -/
def batch {S I O E : Type} (step : S → I → Except E O × S) (state : S) :
    List I → Except E (List O)
  | [] => .ok []
  | x :: xs => match step state x with
    | (.error e, _) => .error e
    | (.ok y, next) => (batch step next xs).map (y :: ·)

theorem batch_length {S I O E : Type} (step : S → I → Except E O × S)
    (s : S) (xs : List I) (ys : List O) (h : batch step s xs = .ok ys) :
    ys.length = xs.length := by
  induction xs generalizing s ys with
  | nil => simp [batch] at h; simp [← h]
  | cons x xs ih =>
    cases hstep : step s x with
    | mk a t =>
      cases a with
      | error => simp [batch, hstep] at h
      | ok y =>
        cases ht : batch step t xs with
        | error => simp [batch, hstep, ht, Except.map] at h
        | ok zs =>
          simp [batch, hstep, ht, Except.map] at h
          simp [← h, ih t zs ht]

inductive Spelling (T : Type) where
  | physicalDefault
  | variable (name : T)
  | malformedVariable
  | rdf (lexical : T)

open Classical in
/-- Exactly the lexical value supplied by the RDF writer for the successful
    parse of this input. Neither the original escape sequence nor another
    column's parsed value is a permissible replacement. -/
noncomputable def canonical {T P O : Type} (copy : T → O) (d : T) (parse : T → Option P)
    (kind : P → Kind) (emit : P → O) (place : Place) : Spelling T → Option O
  | .physicalDefault => if LexicalDefault place then some (copy d) else none
  | .variable x => some (copy x)
  | .malformedVariable => none
  | .rdf x => (parse x).bind fun term =>
      if Accepts place (kind term) then some (emit term) else none

end RuleIR

namespace RuleIR

inductive Paired {A B : Type} (rel : A → B → Prop) : List A → List B → Prop
  | nil : Paired rel [] []
  | cons {a b xs ys} : rel a b → Paired rel xs ys → Paired rel (a :: xs) (b :: ys)

/-- A successful lowering has one output per body position. Repeated atoms
    and filters remain repeated. No prefix is a valid result on failure. -/
def Completed {A B : Type} (rel : A → Option B → Prop) (xs : List A)
    (out : Option (List B)) : Prop :=
  match out with
  | none => ∃ x ∈ xs, rel x none
  | some ys => Paired (fun x y => rel x (some y)) xs ys

theorem completed_length {A B : Type} {rel : A → Option B → Prop}
    {xs : List A} {ys : List B} (ok : Completed rel xs (some ys)) :
    xs.length = ys.length := by
  change Paired _ xs ys at ok
  induction ok <;> simp_all

end RuleIR
