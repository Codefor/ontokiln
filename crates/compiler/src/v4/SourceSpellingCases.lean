import crates.compiler.src.v4.SourceSpelling

theorem delimited_iri :
    SourceSpelling.iriSpelling "urn:é/%2F" = "<urn:é/%2F>" := by decide

theorem literal_and_iri_keep_distinct_local_ids :
    SourceSpelling.localLookup (Sum.inl "urn:same")
      (SourceSpelling.localRows [("urn:same", 0)] [("urn:same", 1)]) = some 0 ∧
    SourceSpelling.localLookup (Sum.inr "urn:same")
      (SourceSpelling.localRows [("urn:same", 0)] [("urn:same", 1)]) = some 1 := by decide
