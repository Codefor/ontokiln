import Lean.Util.CollectAxioms
import Lean.Elab.Command
import crates.reasoner.src.parameters.traversal
import VisitorRust

namespace ParameterWalk

-- Constructor coverage, role, multiplicity, order and concrete field sources.
theorem edges_correct : extracted = required := by rfl

theorem visit_correct {S E T : Type} (act : S → T → Except E S) (tree : Forest T) (s : S) :
    visit extracted act tree s = (slots tree).foldlM act s := by
  rw [edges_correct, traversal]

open Lean in
run_cmd do
  for a in ← Lean.collectAxioms ``visit_correct do
    unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
      throwError "visit_correct uses unexpected axiom {a}"

end ParameterWalk
