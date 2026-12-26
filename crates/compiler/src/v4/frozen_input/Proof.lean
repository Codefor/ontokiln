import Lean.Util.CollectAxioms
import Lean.Elab.Command
import FrozenInputRust
import crates.compiler.src.v4.frozen_input.Spec

open Aeneas Aeneas.Std
open scoped Aeneas

namespace FrozenInput.Source

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

open ontokiln_compiler.v4 ontokiln_compiler.v4.frozen_input

def syntaxOf : frozen_input.Syntax → FrozenInput.Syntax
  | .Turtle => .turtle
  | .TriG => .trig
  | .NTriples => .ntriples
  | .NQuads => .nquads

def attemptOf {P E : Type} : frozen_input.Attempt P E → FrozenInput.Attempt P E
  | .Accepted p => .accepted p
  | .SyntaxError e => .syntaxError e
  | .OtherError e => .otherError e

def answerOf {P E : Type} : Answer P E → Option (Except E P)
  | .Accepted p => some (.ok p)
  | .Failed e => some (.error e)
  | .DigestMismatch => none

def baseOf {B E : Type} : core.result.Result B E → Except E B
  | .Ok b => .ok b
  | .Err e => .error e

variable {C B H P E D : Type}
variable {adapter : Decoder D C B H P E}

structure DecoderLaw
    (digest : List U8 → H)
    (interpret : C → List U8 → FrozenInput.Syntax → Option B → FrozenInput.Attempt P E)
    (pathBase : C → Except E B) : Prop where
  checksum : ∀ bytes, adapter.digest bytes ⦃ d => d = digest bytes.val ⦄
  equal : ∀ a b, adapter.same_digest a b ⦃ yes => yes = true ↔ a = b ⦄
  parses : ∀ ctx bytes grammar base, adapter.decode ctx bytes grammar base ⦃ attempt =>
    attemptOf attempt = interpret ctx bytes.val (syntaxOf grammar) base ⦄
  localBase : ∀ ctx, adapter.file_base ctx ⦃ r => baseOf r = pathBase ctx ⦄

private theorem finish_correct (result : frozen_input.Attempt P E) :
    finish result ⦃ answer => answerOf answer = some (close (attemptOf result)) ⦄ := by
  cases result <;> simp [finish, answerOf, close, attemptOf]

private theorem decode_snapshot_correct
    {digest : List U8 → H}
    {interpret : C → List U8 → FrozenInput.Syntax → Option B → FrozenInput.Attempt P E}
    {pathBase : C → Except E B}
    (law : DecoderLaw (adapter := adapter) digest interpret pathBase)
    (ctx : C) (snapshot : Slice U8) (grammar : frozen_input.Syntax) (base : Option B) :
    decode_snapshot adapter ctx snapshot grammar base ⦃ r =>
      answerOf r = some (decode (syntaxOf grammar) base
        (interpret ctx snapshot.val (syntaxOf grammar)) (pathBase ctx)) ⦄ := by
  unfold decode_snapshot
  cases base with
  | some explicit =>
    apply Aeneas.Std.WP.spec_bind (law.parses ctx snapshot grammar (some explicit))
    intro first hFirst
    simpa only [explicit_base, ← hFirst] using finish_correct first
  | none =>
    apply Aeneas.Std.WP.spec_bind (law.parses ctx snapshot grammar none)
    intro first hFirst
    cases first with
    | Accepted p =>
      cases grammar <;> simp only [syntaxOf] at hFirst <;> simp [retry_allowed, finish, answerOf, decode, externalBase,
        syntaxOf, ← hFirst, attemptOf, close]
    | OtherError e =>
      cases grammar <;> simp only [syntaxOf] at hFirst <;> simp [retry_allowed, finish, answerOf, decode, externalBase,
        syntaxOf, ← hFirst, attemptOf, close]
    | SyntaxError e =>
      cases grammar with
      | NTriples =>
        simp only [syntaxOf] at hFirst
        simp [retry_allowed, finish, answerOf, decode, externalBase, syntaxOf, ← hFirst, attemptOf, close]
      | NQuads =>
        simp only [syntaxOf] at hFirst
        simp [retry_allowed, finish, answerOf, decode, externalBase, syntaxOf, ← hFirst, attemptOf, close]
      | Turtle | TriG =>
        simp only [syntaxOf] at hFirst
        simp only [retry_allowed, Aeneas.Std.bind_ok, ite_true]
        apply Aeneas.Std.WP.spec_bind (law.localBase ctx)
        intro localResult hBase
        cases localResult with
        | Err ioError =>
          simp [answerOf, decode, externalBase, syntaxOf, ← hFirst, attemptOf, ← hBase, baseOf, Except.bind]
        | Ok localUrl =>
          apply Aeneas.Std.WP.spec_bind (law.parses ctx snapshot _ (some localUrl))
          intro second hSecond
          simp only [syntaxOf] at hSecond
          simpa [decode, externalBase, syntaxOf, ← hFirst, attemptOf, ← hBase, baseOf, Except.bind, ← hSecond]
            using finish_correct second

open Classical in
theorem verify_observed_correct
    {digest : List U8 → H}
    {interpret : C → List U8 → FrozenInput.Syntax → Option B → FrozenInput.Attempt P E}
    {pathBase : C → Except E B}
    (law : DecoderLaw (adapter := adapter) digest interpret pathBase)
    (ctx : C) (snapshot : Slice U8) (grammar : frozen_input.Syntax) (base : Option B) (observed expected : H) :
    verify_observed adapter ctx snapshot grammar base observed expected ⦃ r =>
      if observed = expected then
        answerOf r = some (decode (syntaxOf grammar) base (interpret ctx snapshot.val (syntaxOf grammar)) (pathBase ctx))
      else answerOf r = none ⦄ := by
  unfold verify_observed
  apply Aeneas.Std.WP.spec_bind (law.equal observed expected)
  intro yes hMatches
  cases yes with
  | false =>
    have bad : observed ≠ expected := by
      intro forgone
      exact Bool.false_ne_true (hMatches.mpr forgone)
    simp [answerOf, bad]
  | true =>
    simpa only [hMatches.mp rfl, ite_true] using decode_snapshot_correct law ctx snapshot grammar base

open Classical in
theorem verify_correct
    {digest : List U8 → H}
    {interpret : C → List U8 → FrozenInput.Syntax → Option B → FrozenInput.Attempt P E}
    {pathBase : C → Except E B}
    (law : DecoderLaw (adapter := adapter) digest interpret pathBase)
    (ctx : C) (snapshot : Slice U8) (grammar : frozen_input.Syntax) (base : Option B) (expected : H) :
    verify adapter ctx snapshot grammar base expected ⦃ r =>
      if digest snapshot.val = expected then
        answerOf r = some (decode (syntaxOf grammar) base (interpret ctx snapshot.val (syntaxOf grammar)) (pathBase ctx))
      else answerOf r = none ⦄ := by
  unfold verify
  apply Aeneas.Std.WP.spec_bind (law.checksum snapshot)
  intro observed hHash
  apply Aeneas.Std.WP.spec_bind (law.equal observed expected)
  intro yes hMatches
  cases yes with
  | false =>
    have bad : digest snapshot.val ≠ expected := by
      intro forgone
      exact Bool.false_ne_true (hMatches.mpr (hHash.trans forgone))
    simp [answerOf, bad]
  | true =>
    have good := hHash.symm.trans (hMatches.mp rfl)
    simpa only [good, ite_true] using decode_snapshot_correct law ctx snapshot grammar base

open Lean in
run_cmd do
  for theoremName in [``verify_correct, ``verify_observed_correct] do
    for dependency in ← Lean.collectAxioms theoremName do
      unless dependency ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{theoremName} uses unexpected axiom {dependency}"

end FrozenInput.Source
