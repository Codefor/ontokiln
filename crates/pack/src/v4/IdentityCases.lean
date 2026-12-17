import crates.pack.src.v4.RdfIdentity

namespace RDF.IdentityCases
open Identity Image

private def fact (name doc : String) : Fact :=
  ⟨⟨none, ⟨.iri name, "urn:p", .resource (.iri "urn:z")⟩⟩, true, [doc]⟩
private def tab (name : String) (docs : List String) : Tables :=
  ⟨[name, "urn:p", "urn:z"].map (Term.resource ∘ Resource.iri), docs⟩
private def original := tab "urn:A" ["乙", "empty", "甲"]

theorem document_order :
    agrees original original = true ∧
    agrees original (tab "urn:A" ["甲", "empty", "乙"]) = false ∧
    agrees original (tab "urn:A" ["乙", "甲"]) = false ∧
    replay original (tab "urn:A" ["甲", "empty", "乙"]) [fact "urn:A" "乙"] =
      some [fact "urn:A" "甲"] := by decide

theorem term_identity :
    agrees original (tab "urn:a" original.documents) = false ∧
    agrees original {original with terms := original.terms ++ [.resource (.iri "urn:zz")]} = false ∧
    replay original (tab "urn:a" original.documents) [fact "urn:A" "乙"] =
      some [fact "urn:a" "乙"] := by decide

theorem word_bytes :
    unpack [0] [] = some [] ∧ unpack [0,1,4] [65,231,148,178] = some ["A","甲"] ∧
    unpack [0,2,4] [65,231,148,178] = none ∧ unpack [0,1] [255] = none := by decide

theorem strict_offsets :
    unpack [] [] = none ∧ unpack [1,2] [65,66] = none ∧ unpack [0,1] [65,66] = none ∧
    unpack [0,1,1] [65] = none ∧ unpack [0,2,1,3] [65,66,67] = none ∧
    unpack [0,2] [65] = none := by decide

end RDF.IdentityCases
