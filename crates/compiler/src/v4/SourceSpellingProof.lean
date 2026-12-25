import DecisionRust
import crates.compiler.src.v4.SourceSpelling

/-! C3. The production projection binds named-node ownership, reserve,
insert, push, the kind tag and the fallback formatter. The Rust string
and OxRDF operations supply the raw IRI and preserve its bytes. -/
namespace SourceSpelling

theorem counteririframe : Captured.sourceIri "urn:é/%2F" = "<urn:é/%2F>" := by decide

theorem iri_spelling (iri : String) : Captured.sourceIri iri = iriSpelling iri := rfl

theorem iri_bytes (iri : String) :
    (Captured.sourceIri iri).utf8ByteSize = iri.utf8ByteSize + 2 := by
  simp only [Captured.sourceIri, String.utf8ByteSize_append]
  have openBytes : "<".utf8ByteSize = 1 := by decide
  have closeBytes : ">".utf8ByteSize = 1 := by decide
  omega

end SourceSpelling
