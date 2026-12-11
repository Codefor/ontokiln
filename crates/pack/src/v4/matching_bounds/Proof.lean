module
prelude
public import Expected
import Anneal.LoopInv
import Anneal.MirSymExec
import Anneal.MirWp.MarkerCrate

namespace Proof

open Trusted.MirAst Trusted.MirSemantics
open Anneal.MirWp Anneal.MirWp.MarkerCrate Anneal.MirSymExec Anneal.MirTotal Anneal.LoopInv

private def scalarEnv (graph high : Spec.Word) : SymEnv
  | 0 => Spec.scalar graph
  | _ => Spec.scalar high

private def symWord (i : Nat) : SymScalar := .var i .i32 false

private def args : List SymVal := [.scalar (symWord 0), .scalar (symWord 1)]

private theorem graphTrunc (w : Spec.Word) :
    truncateBitsComp .i32 (BitVec.ofNat 128 w.val) = BitVec.ofNat 128 w.val := by
  rw [truncateBitsComp_eq, truncateBits_u32_ofNat w.isLt]

private theorem args_eval (graph high : Spec.Word) :
    args.map (SymVal.eval (scalarEnv graph high)) = (Spec.call graph high).args := by
  simp only [args, symWord, List.map_cons, List.map_nil, SymVal.eval, SymScalar.eval,
    scalarEnv, Spec.call, Spec.scalar, graphTrunc]

private theorem word_valid (w : Spec.Word) :
    checkVal (Spec.scalar w) (.int .i32 false) = true :=
  checkVal_u32Val w.isLt

private theorem args_valid (graph high : Spec.Word) :
    ValidEntryArgs Captured.body_0 (Spec.call graph high).args := by
  change checkArgsMatch (Spec.call graph high).args
    [.int .i32 false, .int .i32 false] = true
  simp only [Spec.call, checkArgsMatch, word_valid, Bool.true_and]

private theorem word_of_valid {v : Val} (h : checkVal v (.int .i32 false) = true) :
    ∃ w : Spec.Word, v = Spec.scalar w := by
  let ⟨bits, hv, htrunc⟩ := checkVal_int_iff.mp h
  have hfit : bits.toNat < 4294967296 := by
    have ht := congrArg BitVec.toNat htrunc
    rw [toNat_truncateBits] at ht
    rw [← ht]
    exact Nat.mod_lt _ (by decide)
  have bitsEq : BitVec.ofNat 128 bits.toNat = bits :=
    bitVec_eq_of_toNat_eq (toNat_ofNat_u32 hfit)
  refine ⟨⟨bits.toNat, hfit⟩, ?_⟩
  change v = .scalar ⟨.i32, false, BitVec.ofNat 128 bits.toNat⟩
  rw [bitsEq, hv]

private theorem validArguments {values : List Val}
    (valid : ValidEntryArgs Captured.body_0 values) :
    ∃ graph high : Spec.Word, values = (Spec.call graph high).args := by
  change checkArgsMatch values [.int .i32 false, .int .i32 false] = true at valid
  let ⟨_, _, cons₁, firstWord, tail₁⟩ := checkArgsMatch_cons_iff.mp valid
  let ⟨_, _, cons₂, secondWord, tail₂⟩ := checkArgsMatch_cons_iff.mp tail₁
  let ⟨graph, hg⟩ := word_of_valid firstWord
  let ⟨high, hh⟩ := word_of_valid secondWord
  refine ⟨graph, high, ?_⟩
  rw [cons₁, cons₂, checkArgsMatch_nil_iff.mp tail₂, hg, hh]
  rfl

private theorem unsignedLe (g h : Spec.Word) :
    evalBinOpComp .le (Spec.scalar g) (Spec.scalar h) =
      .ok (.bool (PackKeyOrder.graphAtMost g.val h.val)) := by
  unfold Spec.scalar evalBinOpComp
  simp only [decodeScalarComp_eq, decodeScalar_u32_ofNat g.isLt, decodeScalar_u32_ofNat h.isLt]
  rfl

private def symbolicResult : SymVal := .bool (.cmp .le (symWord 0) (symWord 1))

-- This is a kernel-checked symbolic run of the current Rust MIR, not a second
-- implementation of the comparison. Changing <= to < changes the run result.
private theorem capturedRun :
    symRun Captured.body_0 16 (symEntry Captured.body_0 args) = .ret symbolicResult := by
  rfl

private theorem result_eval (g h : Spec.Word) :
    symbolicResult.eval (scalarEnv g h) = .bool (PackKeyOrder.graphAtMost g.val h.val) := by
  unfold symbolicResult
  simp only [SymVal.eval, SymBool.eval, symWord, SymScalar.eval, scalarEnv, Spec.scalar, graphTrunc]
  change (match evalBinOpComp .le (Spec.scalar g) (Spec.scalar h) with
    | .ok (.bool b) => Val.bool b
    | _ => Val.bool false) = _
  rw [unsignedLe]

private theorem executes (graph high : Spec.Word) :
    Executes Captured.body_0 (mkState 0 0
      (initLocalsLoop Captured.body_0 (Spec.call graph high).args 0 Captured.body_0.locals))
      (.bool (PackKeyOrder.graphAtMost graph.val high.val)) := by
  have execution := symRun_executes capturedRun (scalarEnv graph high)
  rw [symEntry_toState, args_eval, result_eval] at execution
  exact execution

private theorem correctness (graph high : Spec.Word) :
    ReturnsTotal Captured.program 0 (Spec.call graph high).args
      (.bool (PackKeyOrder.graphAtMost graph.val high.val)) :=
  total_of_executes rfl rfl (args_valid graph high) (executes graph high)

public theorem verify : Expected.claim := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, correctness⟩
  intro id body found
  cases id with
  | zero =>
      have hBody : Captured.body_0 = body := Option.some.inj found
      subst body
      apply bodyVerified_of_safe found rfl
      intro values valid _
      let ⟨graph, high, hargs⟩ := validArguments valid
      rw [hargs]
      exact executes_safe (executes graph high)
  | succ id => cases found

end Proof
