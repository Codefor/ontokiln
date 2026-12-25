import crates.compiler.src.v4_materialize.RuleVocabulary

open RuleVocabulary

theorem dictionary_position :
    idOf ["\"a\"", "<urn:g>", "<urn:q>"] "<urn:g>" = some 1 ∧
      idOf ["\"a\"", "<urn:g>", "<urn:q>"] "\"a\"" = some 0 ∧
      idOf ["\"a\"", "<urn:g>", "<urn:q>"] "<urn:p>" = none := by decide

theorem incremental_only :
    translationRows false 27 = 0 ∧ translationRows true 27 = 27 := by decide
