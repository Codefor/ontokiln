import src.query.ConstructChain

namespace RDF.ChainCases
open Fresh

private def swap : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => n + 2

private theorem involution : Function.LeftInverse swap swap := by
  intro n
  match n with
  | 0 | 1 | _ + 2 => rfl

private def flip (s : String) : Move := ⟨s,swap,swap,involution,involution⟩

/-- The parent and its child were allocated by different invocations.
The same edge must retain both changes, while the source node stays put. -/
theorem keep_history :
    carry triple [flip "B",flip "A"]
        ⟨.blank "A" (name 0 "k"),"hop",.resource (.blank "B" (name 1 "k"))⟩ =
      ⟨.blank "A" "1:k","hop",.resource (.blank "B" "0:k")⟩ ∧
    carry row [flip "B",flip "A"]
        [("root",.resource (.blank "source" (name 0 "k"))),("x",.resource (.blank "A" (name 1 "k")))] =
      [("root",.resource (.blank "source" "0:k")),("x",.resource (.blank "A" "0:k"))] := by
  simp [carry,flip,triple,resource,term,row,binding,relabel,split_name,swap]
  decide +kernel

end RDF.ChainCases
