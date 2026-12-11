module
prelude
public import Trusted.MirSemantics

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

/-- Count the bound positions before the first unbound position. -/
def prefixLength (first second third : Bool) : Nat :=
  if first then (if second then (if third then 3 else 2) else 1) else 0

/-- Maximize the prefix length. Resolve a tie by the order SPO, POS, OSP. -/
def expectedIndex (s p o : Bool) : Nat :=
  let spo := prefixLength s p o
  let pos := prefixLength p o s
  let osp := prefixLength o s p
  if pos ≤ spo ∧ osp ≤ spo then 0 else if osp ≤ pos then 1 else 2

def call (s p o : Bool) : Query :=
  { args := [.bool s, .bool p, .bool o] }

def expectedReturn (s p o : Bool) : TerminalOut :=
  .returned ⟨.scalar ⟨.isize, false, BitVec.ofNat 128 (expectedIndex s p o)⟩, ⟨[]⟩⟩

noncomputable def conforms (program : Program) : Prop :=
  ∀ s p o : Bool,
    let entry := entryProgForBody program 0
    let input := call s p o
    SatisfiesPost entry input (fun out => out = expectedReturn s p o) ∧
      (¬ Diverges entry input) ∧ Behavior entry input (expectedReturn s p o)

noncomputable def specs : Specs := { property := conforms }

end Spec

end
