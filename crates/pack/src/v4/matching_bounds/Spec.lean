module
prelude
public import Trusted.MirSemantics
public import OrderSpec

@[expose] public section

namespace Spec

open Trusted.MirAst Trusted.MirSemantics

abbrev Word := Fin 4294967296

def scalar (word : Word) : Val :=
  .scalar ⟨.i32, false, BitVec.ofNat 128 word.val⟩

def call (graph high : Word) : Query :=
  { args := [scalar graph, scalar high] }

def expectedReturn (graph high : Word) : TerminalOut :=
  .returned ⟨.bool (PackKeyOrder.graphAtMost graph.val high.val), ⟨[]⟩⟩

noncomputable def conforms (program : Program) : Prop :=
  ∀ graph high : Word,
    let entry := entryProgForBody program 0
    let input := call graph high
    SatisfiesPost entry input (fun out => out = expectedReturn graph high) ∧
      (¬ Diverges entry input) ∧ Behavior entry input (expectedReturn graph high)

noncomputable def specs : Specs := { property := conforms }

end Spec

end
