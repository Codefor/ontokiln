import DecisionRust
import crates.pack.src.v4.ValidationBudget

/-! K33. The Rust projection fixes the order of final checks, including
the predecessor shared by successive index windows. Key construction and
strict comparison reuse the matching kernel. The model checks composition
including the first invalid row or order error. -/
namespace PackValidation

theorem countervalidationwindow :
    Captured.validationDue 256 = true ∧ Captured.validationDue 255 = false := by decide

theorem counterdictionaryblank :
    Captured.dictionaryResource (Captured.dictionaryKind 1) = true := by decide

/-- After parsing and canonical spelling validation, one kind preserves
the resource and predicate checks on every RDF term. -/
theorem dictionary_roles (term : RDF.Term) :
    Captured.dictionaryResource (Captured.dictionaryKind (termCode term)) =
      resourcePosition term ∧
    Captured.dictionaryIri (Captured.dictionaryKind (termCode term)) =
      predicatePosition term := by
  cases term with
  | resource value => cases value <;> exact ⟨rfl, rfl⟩
  | literal => exact ⟨rfl, rfl⟩
  | triple => exact ⟨rfl, rfl⟩

theorem window_due (position : Nat) :
    Captured.validationDue position = due position := by rfl

theorem predecessor_carry (previous : Option Nat) (first rest : List (Option Nat)) :
    scan previous (first ++ rest) =
      (scan previous first).bind (fun carry => scan carry rest) := by
  induction first generalizing previous with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | none => rfl
    | some current =>
      by_cases bad : previous.any (fun key => key ≥ current) = true
      · simp [scan, bad, Except.bind]
      · simp [scan, bad, ih]

theorem delivery_gate (valid live : Bool) :
    Captured.releaseValidatedPack valid live = canReturn valid live := by rfl

end PackValidation
