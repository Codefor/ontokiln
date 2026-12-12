import Lean.Util.CollectAxioms
import Lean.Elab.Command
import PackWireRust
import crates.pack.src.v4.frame

open Aeneas Aeneas.Std ontokiln_pack.v4
open scoped Aeneas

namespace PackFrame.Source

def outcome : frame.Checked → Outcome U8
  | .Truncated => .truncated
  | .Magic => .badMagic
  | .Version v => .version v.val
  | .Length => .length
  | .Checksum => .checksum
  | .Body body => .body body.val

variable {C E S F : Type}

structure CodecLaw (codec : frame.Codec C) (spec : Codec U8) : Prop where
  part : ∀ (x : Slice U8) (a b : Usize), a.val ≤ b.val → b.val ≤ x.val.length →
    codec.part x a b ⦃ r => r.val = (x.val.drop a.val).take (b.val - a.val) ⦄
  magic : ∀ x, codec.magic x ⦃ r => r = spec.magic x.val ⦄
  version : ∀ (x : Slice U8), x.val.length = 4 →
    codec.little32 x ⦃ r => r.val = spec.little32 x.val ⦄
  length : ∀ (x : Slice U8), x.val.length = 8 →
    codec.little64 x ⦃ r => r.val = spec.little64 x.val ⦄
  hash : ∀ body digest, codec.«matches» body digest ⦃ r =>
    r = true ↔ spec.sha256 body.val = digest.val ⦄

private theorem header : HEADER_BYTES ⦃ n => n.val = 52 ⦄ := by
  unfold HEADER_BYTES
  step*

private theorem version : FORMAT_VERSION.val = 4 := by unfold FORMAT_VERSION; decide

theorem verify_correct {codec : frame.Codec C} {spec : Codec U8}
    (law : CodecLaw codec spec) (bytes : Slice U8) :
    frame.verify codec bytes ⦃ r => outcome r = read spec bytes.val ⦄ := by
  have fmt := version
  unfold frame.verify read
  apply Aeneas.Std.WP.spec_bind header
  intro n size
  split
  · have short : bytes.val.length < 52 := by scalar_tac
    simp [outcome, short]
  · have fits : 52 ≤ bytes.val.length := by scalar_tac
    rw [ite_eq_right (Nat.not_lt_of_ge fits)]
    apply Aeneas.Std.WP.spec_bind (law.part bytes 0#usize 8#usize (by decide) (by scalar_tac))
    intro m slice
    have front : m.val = bytes.val.take 8 := by simpa using slice
    apply Aeneas.Std.WP.spec_bind (law.magic m)
    intro b eq
    rw [front] at eq
    rw [← eq]
    split
    · rename_i yes
      simp only [yes, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply Aeneas.Std.WP.spec_bind (law.part bytes 8#usize 12#usize (by decide) (by scalar_tac))
      intro v field
      have four : v.val = (bytes.val.drop 8).take 4 := by simpa using field
      apply Aeneas.Std.WP.spec_bind (law.version v (by rw [four, List.length_take, List.length_drop]; omega))
      intro value ver
      rw [four] at ver
      rw [← ver]
      split
      · have wrong : value.val ≠ 4 := by scalar_tac
        simp [outcome, wrong]
      · have right : value.val = 4 := by scalar_tac
        simp only [right, ne_eq, not_true_eq_false, ↓reduceIte]
        apply Aeneas.Std.WP.spec_bind (law.part bytes n (Slice.len bytes) (by scalar_tac) (by simp))
        intro body payload
        have data : body.val = bytes.val.drop 52 := by
          rw [payload, size]
          exact List.take_of_length_le (by simp [Slice.len])
        apply Aeneas.Std.WP.spec_bind (law.part bytes 12#usize 20#usize (by decide) (by scalar_tac))
        intro l lengthField
        have eight : l.val = (bytes.val.drop 12).take 8 := by simpa using lengthField
        apply Aeneas.Std.WP.spec_bind (law.length l (by rw [eight, List.length_take, List.length_drop]; omega))
        intro length actual
        rw [eight] at actual
        rw [← actual, ← data]
        have capacity : (Slice.len body).val ≤ UScalar.max .U64 := by
          rw [UScalar.max_UScalarTy_U64_eq]
          have platform : Usize.max ≤ U64.max := by
            rcases Usize.bounds_eq with h | h <;> rw [h]
            · simp [U32.max_eq, U64.max_eq]
          exact (Slice.length_ineq body).trans platform
        apply Aeneas.Std.WP.spec_bind (UScalar.cast_inBounds_spec .U64 (Slice.len body) capacity)
        intro count countEq
        split
        · have wrong : length.val ≠ body.val.length := by scalar_tac
          simp [outcome, wrong]
        · have right : length.val = body.val.length := by scalar_tac
          apply Aeneas.Std.WP.spec_bind (law.part bytes 20#usize n (by scalar_tac) (by omega))
          intro stored checksum
          have digest : stored.val = (bytes.val.drop 20).take 32 := by
            rw [size] at checksum
            simpa using checksum
          apply Aeneas.Std.WP.spec_bind (law.hash body stored)
          intro good matchesHash
          rw [digest] at matchesHash
          split
          · rename_i goodHash
            simp [outcome, matchesHash.mp goodHash]
          · rename_i wrongHash
            simp [outcome, mt matchesHash.mpr wrongHash]
    · rename_i no
      simp [outcome, no]

def event : frame.Event → Event U8
  | .Magic => .magic
  | .Version v => .version v.val
  | .Length n => .length n.val
  | .Digest payload => .digest payload.val
  | .Bytes payload => .bytes payload.val
  | .SyncFile => .syncFile
  | .InstallNoReplace => .installNoReplace
  | .SyncDirectory => .syncDirectory

def result : core.result.Result Unit E → Except E Unit
  | .Ok _ => .ok ()
  | .Err e => .error e

def SinkLaw (sink : frame.Sink F E) (see : F → S) (act : Action U8 S E) : Prop :=
  ∀ f cmd, sink.send f cmd ⦃ p => (result p.1, see p.2) = act (see f) (event cmd) ⦄

local macro "send_step" law:ident file:ident cmd:term:max next:ident : tactic => `(tactic|
  (apply Aeneas.Std.WP.spec_bind ($law $file $cmd)
   rintro ⟨response, $next⟩ transition
   simp [event, version] at transition
   rw [execute, ← transition]
   cases response
   case Err e =>
     simp [result, core.result.Result.Insts.CoreOpsTry.branch,
       core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
   rename_i u
   cases u
   simp [result, core.result.Result.Insts.CoreOpsTry.branch]))

set_option maxHeartbeats 900000 in
/-- The law describes one file operation, including its error and state on
    failure. The source determines the entire trace and stops at first error. -/
theorem publish_correct {sink : frame.Sink F E} {see : F → S} {act : Action U8 S E}
    (law : SinkLaw sink see act) (temp : F) (body : Slice U8) :
    frame.publish sink temp body ⦃ r =>
      (result r.1, see r.2) = execute act (see temp) (protocol body.val) ⦄ := by
  unfold frame.publish protocol
  send_step law temp (frame.Event.Magic) a
  send_step law a (frame.Event.Version FORMAT_VERSION) b
  send_step law b (frame.Event.Length (Slice.len body)) c
  send_step law c (frame.Event.Digest body) d
  send_step law d (frame.Event.Bytes body) e
  send_step law e (frame.Event.SyncFile) f
  send_step law f (frame.Event.InstallNoReplace) g
  apply Aeneas.Std.WP.spec_mono (law g .SyncDirectory)
  intro p h
  simp only [event] at h
  rw [execute, ← h]
  cases p.1 <;> simp [result, execute]

open Lean in
run_cmd do
  for n in [``verify_correct, ``publish_correct] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {a}"

end PackFrame.Source
