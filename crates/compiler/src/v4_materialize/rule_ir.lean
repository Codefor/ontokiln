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
    ((place = .graph ∨ place = .subject) → kind ≠ .literal)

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
