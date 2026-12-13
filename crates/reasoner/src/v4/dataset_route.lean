/-! Scope policy for the Dataset adapter. The overlay is request-local and can
participate only in the default graph. Base Pack rows cannot contain a bound term
absent from the Pack dictionary. -/
namespace DatasetRoute

inductive Scope where
  | defaultGraph
  | allNamed
  | named (listed : Bool)
  | absentNamed

inductive Source where
  | baseDefault
  | baseAllNamed
  | baseOneNamed
  | overlay
  deriving DecidableEq

def Allowed (scope : Scope) (packTerms : Bool) (source : Source) : Prop :=
  match source, scope with
  | .overlay, .defaultGraph => True
  | .baseDefault, .defaultGraph | .baseAllNamed, .allNamed => packTerms = true
  | .baseOneNamed, .named listed => packTerms = true ∧ listed = true
  | _, _ => False

end DatasetRoute

namespace DatasetRoute

/-- The default graph contains every matching triple once even if it occurs
    both in the base union and in a request's derived facts. -/
def Merged {R : Type} (base added : List R) (matchesRow : R → Prop) (result : List R) :=
  result.Nodup ∧ ∀ row, row ∈ result ↔ row ∈ base ∨ (row ∈ added ∧ matchesRow row)

theorem merge_exact {R : Type} (base added : List R) (keep matchesRow : R → Bool)
    (distinctBase : base.Nodup) (distinctAdded : added.Nodup)
    (complete : ∀ x ∈ base, matchesRow x = true)
    (disjoint : ∀ x, keep x = true ↔ x ∉ added) :
    Merged base added (fun row => matchesRow row = true)
      (base.filter keep ++ added.filter matchesRow) := by
  refine ⟨List.nodup_append.mpr ⟨distinctBase.filter _, distinctAdded.filter _, ?_⟩, ?_⟩
  · intro x hx y hy same
    subst y
    exact (disjoint x).mp (List.mem_filter.mp hx).2 (List.mem_filter.mp hy).1
  · intro row
    simp only [List.mem_append, List.mem_filter, disjoint]
    constructor
    · exact fun h => h.imp And.left id
    · rintro (old | extra)
      · by_cases present : row ∈ added
        · exact .inr ⟨present, complete row old⟩
        · exact .inl ⟨old, present⟩
      · exact .inr extra

end DatasetRoute

namespace DatasetRoute

/-- A physical row only contributes its graph to the catalog if it has one.
    The union catalog is the disjunction of the two origin predicates. -/
def Listed {I : Type} (rows : List (I × Bool)) (physicalDefault graph : I)
    (origin : Option Bool) : Prop :=
  graph ≠ physicalDefault ∧ ∃ flag, (graph, flag) ∈ rows ∧ (origin = none ∨ origin = some flag)

theorem catalog_union {I : Type} (rows : List (I × Bool)) (d g : I) :
    Listed rows d g none ↔ Listed rows d g (some true) ∨ Listed rows d g (some false) := by
  constructor
  · rintro ⟨h, b, hb, _⟩
    cases b
    · exact .inr ⟨h, false, hb, .inr rfl⟩
    · exact .inl ⟨h, true, hb, .inr rfl⟩
  · rintro (⟨h, b, hb, _⟩ | ⟨h, b, hb, _⟩) <;> exact ⟨h, b, hb, .inl rfl⟩

end DatasetRoute
