import src.shacl.RdfBatch

namespace RDF.BatchCases
open Validation
private def a := Term.resource (.iri "urn:x")
private def b := Term.literal (plain "urn:x")
private def c := Term.literal (.language "urn:x" "fr" none)
private def base : Violation := ⟨.resource (.iri "S"),a,.resource (.iri "C"),none,none,"m"⟩
private def targets := [Target.node a,.node b,.node c,.node a]
private def focus : Job := ⟨base.shape,targets,fun _ x => direct {base with focus := x} [[],[]]⟩
private def value : Job := ⟨base.shape,[.node a],fun _ x =>
  some ([a,b,c,c].map (atNode base x))⟩
private def abort : Job := ⟨base.shape,[.node a],fun _ _ => none⟩

theorem separate :
    report [] [focus] none = some ⟨[(base.shape,[b,c,a])],
      [{base with focus := b},{base with focus := c},base]⟩ ∧
    report [] [value] none = some ⟨[(base.shape,[a])],
      [{base with value := some a},{base with value := some b},{base with value := some c}]⟩ := by
  decide

theorem late_error :
    report [] [value,abort] none = none ∧ report [] [abort,focus] none = none ∧
    report [] [focus,⟨base.shape,[.custom (fun _ => none)],fun _ _ => some []⟩] none = none := by
  decide

theorem scheduled :
    Prepared [] none (fun _ n => direct {base with focus := n} [[],[]])
      [focus] [(base.shape,[b,c,a])] := by
  exact .cons ⟨rfl,by decide,fun _ _ => rfl⟩ .nil

end RDF.BatchCases
