import crates.compiler.src.v4.SourceSpelling

theorem delimited_iri :
    SourceSpelling.iriSpelling "urn:é/%2F" = "<urn:é/%2F>" := by decide

set_option maxRecDepth 4096 in
theorem raw_literal_gate :
    SourceSpelling.literalReusable true [34] = false ∧
    SourceSpelling.literalReusable true [92] = false ∧
    SourceSpelling.literalReusable true [127] = false ∧
    SourceSpelling.literalReusable false [65] = false ∧
    SourceSpelling.literalReusable true (List.replicate 128 65) = true ∧
    SourceSpelling.literalReusable true (List.replicate 129 65) = false := by decide

theorem literal_and_iri_keep_distinct_local_ids :
    SourceSpelling.localLookup (Sum.inl "urn:same")
      (SourceSpelling.localRows [("urn:same", 0)] [("urn:same", 1)]) = some 0 ∧
    SourceSpelling.localLookup (Sum.inr "urn:same")
      (SourceSpelling.localRows [("urn:same", 0)] [("urn:same", 1)]) = some 1 := by decide
