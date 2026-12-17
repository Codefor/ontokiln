import crates.pack.src.v4.Rdf

/-! Examples fixed independently of the executable enumerators. -/
namespace RDF.Examples
def s := Resource.iri "urn:s"
def g := Resource.iri "urn:g"
def o := Term.resource (.iri "urn:o")
def t : Triple := ⟨s, "urn:p", o⟩
def a : Quad := ⟨none, t⟩
def b : Quad := ⟨some g, t⟩

theorem position_cases :
    check ⟨none, .resource s, .resource (.iri "urn:p"), o⟩ = some a ∧
    check ⟨some o, .literal (plain "x"), o, o⟩ = none ∧
    check ⟨none, o, .resource (.blank "a" "n"), o⟩ = none ∧
    check ⟨some (.triple s "urn:p" o), o, o, o⟩ = none := by decide

theorem term_cases :
    plain "x" = .typed "x" "http://www.w3.org/2001/XMLSchema#string" ∧
    tagged "x" "EN" = tagged "x" "en" ∧
    tagged "x" "ar" (some .rtl) ≠ tagged "x" "ar" (some .ltr) ∧
    Literal.typed "01" "urn:int" ≠ .typed "1" "urn:int" ∧
    Resource.iri "urn:%41" ≠ .iri "urn:A" ∧
    Term.literal (plain "urn:o") ≠ o ∧
    Term.triple s "urn:p" (.resource (.blank "doc1" "n")) ≠
      .triple s "urn:p" (.resource (.blank "doc2" "n")) := by decide +kernel

theorem separate_occurrences :
    sources [("one", a), ("two", b), ("one", a), ("three", a)] a = ["one", "three"] ∧
    sources [("one", a)] b = [] := by decide

theorem view_cases :
    quads [a, a] [a, b] .inferred = [b] ∧
    quads [b] [] .asserted = [b] ∧
    quads [] [a] .closure = [a] ∧
    unionGraph [a] [a, b] .inferred = [t] ∧
    unionGraph [a, b] [b] .closure = [t] ∧
    unionGraph [] [] .closure = [] := by decide

theorem logical_views :
    ¬visible (dataset [a] [a, b]) .inferred a ∧
    visible (dataset [a] [a, b]) .inferred b ∧
    visible (dataset [a] [b]) .closure a ∧ visible (dataset [a] [b]) .closure b ∧
    ¬visible (dataset [b] []) .asserted a := by
  simp [visible, dataset, a, b]

theorem named_only :
    defaultGraph (dataset [b] []) .asserted t ∧ ¬visible (dataset [b] []) .asserted a := by
  constructor
  · exact ⟨some g, by simp [visible, dataset, b]⟩
  · simp [visible, dataset, b, a]

end RDF.Examples
