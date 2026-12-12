/-! The publication boundary can enforce an observed completion flag.
    The semantic postcondition requires a sound producer or verified provenance. -/
namespace Publication

variable {P O E : Type}

def expected (marked : P → Bool) (openPack : P → O) (incomplete : E) :
    Except E P → Except E O
  | .error e => .error e
  | .ok p => if marked p then .ok (openPack p) else .error incomplete

theorem publishes_iff (marked : P → Bool) (openPack : P → O) (incomplete : E)
    (candidate : Except E P) (o : O) :
    expected marked openPack incomplete candidate = .ok o ↔
      ∃ p, candidate = .ok p ∧ marked p = true ∧ openPack p = o := by
  cases candidate with
  | error => simp [expected]
  | ok p => cases h : marked p <;> simp [expected, h]

/-- Even a valid load of a marked file cannot establish closure from its
    metadata alone. Here a type and a subclass edge require a third fact. -/
inductive Fact where
  | instance | subclass | inherited
  deriving DecidableEq

def closed (facts : List Fact) : Prop :=
  Fact.instance ∈ facts → Fact.subclass ∈ facts → Fact.inherited ∈ facts

theorem marker_insufficient :
    ∃ p : Bool × List Fact, expected Prod.fst Prod.snd () (.ok p) = .ok p.2 ∧ ¬closed p.2 := by
  exact ⟨(true, [.instance, .subclass]), rfl, by simp [closed]⟩

end Publication
