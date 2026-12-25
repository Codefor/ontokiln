import crates.compiler.src.v4.SourceSpelling

theorem delimited_iri :
    SourceSpelling.iriSpelling "urn:é/%2F" = "<urn:é/%2F>" := by decide
