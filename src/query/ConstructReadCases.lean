import src.query.ConstructRead

namespace RDF.FreshReadCases
open Algebra Fresh

private def oldNode := Resource.blank "A" (name 0 "k")
private def newNode := Resource.blank "A" "1:k"
private def x := Term.resource oldNode
private def y := Term.resource newNode
private def edge (t : Term) : Triple := ⟨.iri "base","via",t⟩

theorem follow_link :
    row "A" Nat.succ [("k",x),("src",.resource (.blank "input" (name 0 "k")))] =
      [("k",y),("src",.resource (.blank "input" "0:k"))] ∧
    (pattern "A" Nat.succ ⟨some (.fixed x),.var "s",.fixed (.resource (.iri "via")),.fixed x⟩).o =
      .fixed y ∧
    (datasetMap "A" Nat.succ ⟨[edge x],[(oldNode,edge x)]⟩).named = [(newNode,edge y)] := by
  simp [row, binding, pattern, slot, datasetMap, triple, term, resource,
    x, y, oldNode, newNode, edge, relabel, split_name]
  decide +kernel

end RDF.FreshReadCases
