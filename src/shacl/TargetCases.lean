import src.shacl.targets

namespace Targets.Cases

-- Both directions matter. Extra, unrelated predicates must not select a shape.
theorem candidates {T : Type} (types predicates : String → Nodes T) (s : T) :
    discovered types predicates s ↔
      types "NodeShape" s ∨ types "PropertyShape" s ∨
      predicates "targetClass" s ∨ predicates "targetNode" s ∨
      predicates "targetSubjectsOf" s ∨ predicates "targetObjectsOf" s ∨
      predicates "target" s := by
  simp [discovered, or_assoc]

end Targets.Cases
