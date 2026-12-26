import crates.pack.src.v4.ValidationBudget

open PackValidation

theorem stopped_validation :
    canReturn true false = false ∧ canReturn false true = false := by decide

theorem dictionary_positions :
    resourcePosition (.resource (.blank "doc" "b")) = true ∧
    resourcePosition (.literal (RDF.plain "value")) = false ∧
    predicatePosition (.resource (.blank "doc" "b")) = false := by decide
