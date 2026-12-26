import DecisionRust
import crates.compiler.src.v4.SourceSpelling

/-! C3. Bind ownership, framing, kind tags and the fallback formatter.
The literal gate selects short xsd:string values that OxRDF emits without
escapes. Rust string and OxRDF operations supply the raw lexical bytes.
The local dictionary projection uses IndexMap and HashMap entry, lookup and
iteration semantics. Their storage, hashing and allocation remain library
operations. -/
namespace SourceSpelling

theorem counteririframe : Captured.sourceIri "urn:é/%2F" = "<urn:é/%2F>" := by decide

theorem iri_spelling (iri : String) : Captured.sourceIri iri = iriSpelling iri := rfl

theorem iri_bytes (iri : String) :
    (Captured.sourceIri iri).utf8ByteSize = iri.utf8ByteSize + 2 := by
  simp only [Captured.sourceIri, String.utf8ByteSize_append]
  have openBytes : "<".utf8ByteSize = 1 := by decide
  have closeBytes : ">".utf8ByteSize = 1 := by decide
  omega

theorem counterrawquote : Captured.sourceLiteralByte 34 = false := by decide

theorem literal_byte (byte : Nat) : Captured.sourceLiteralByte byte = literalAscii byte := by
  apply Bool.eq_iff_iff.mpr
  simp [Captured.sourceLiteralByte, literalAscii]
  omega

theorem literal_eligible (stringType : Bool) (bytes : List Nat) :
    Captured.sourceLiteralUse stringType bytes.length (bytes.all Captured.sourceLiteralByte) =
      literalReusable stringType bytes := by
  have same : Captured.sourceLiteralByte = literalAscii := funext literal_byte
  simp [Captured.sourceLiteralUse, literalReusable, same]

theorem literal_spelling (value : String) : Captured.sourceLiteral value = literalSpelling value := by
  have quote : String.singleton (Char.ofNat 34) = "\"" := by decide
  simp [Captured.sourceLiteral, literalSpelling, quote]

theorem counterlocaltermcount : Captured.localTermCount 3 1 = 4 := by decide

theorem local_count (named : List (α × Nat)) (other : List (β × Nat)) :
    Captured.localTermCount named.length other.length = (localRows named other).length := by
  simp [Captured.localTermCount, localRows]

private theorem find_named [DecidableEq α] [DecidableEq β]
    (key : α) (named : List (α × Nat)) (other : List (β × Nat)) :
    localLookup (Sum.inl key) (localRows named other) = localLookup key named := by
  induction named with
  | nil =>
    induction other with
    | nil => rfl
    | cons row tail ih =>
      obtain ⟨word, id⟩ := row
      simp only [localRows, List.map_nil, List.nil_append, localLookup] at ih
      simp [localRows, localLookup, ih]
  | cons row tail ih =>
    obtain ⟨word, id⟩ := row
    simp only [localRows] at ih
    simp [localRows, localLookup, ih]

private theorem find_other [DecidableEq α] [DecidableEq β]
    (key : β) (named : List (α × Nat)) (other : List (β × Nat)) :
    localLookup (Sum.inr key) (localRows named other) = localLookup key other := by
  induction named with
  | nil =>
    induction other with
    | nil => rfl
    | cons row tail ih =>
      obtain ⟨word, id⟩ := row
      simp only [localRows, List.map_nil, List.nil_append] at ih
      simp [localRows, localLookup, ih]
  | cons row tail ih =>
    obtain ⟨word, id⟩ := row
    simp only [localRows] at ih
    simp [localRows, localLookup, ih]

theorem local_lookup [DecidableEq α] [DecidableEq β]
    (named : List (α × Nat)) (other : List (β × Nat)) (iri : α) (rest : β) :
    Captured.localTermLookup true (localLookup iri named) (localLookup rest other) =
      localLookup (Sum.inl iri) (localRows named other) ∧
    Captured.localTermLookup false (localLookup iri named) (localLookup rest other) =
      localLookup (Sum.inr rest) (localRows named other) :=
  ⟨(find_named iri named other).symm, (find_other rest named other).symm⟩

end SourceSpelling
