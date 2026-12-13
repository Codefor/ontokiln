import ManifestRust
import src.artifact.binding

open Aeneas Aeneas.Std
open scoped Aeneas

namespace ManifestBinding.Source

open ontokiln.artifact.binding

variable {P M H E F : Type}
variable {fmt : Format F P M H E}

def parsed (answer : core.result.Result (P × M) E) : Option (P × M) :=
  match answer with
  | .Ok pair => some pair
  | .Err _ => none

/-- Adapter laws. No collision-freedom, JSON syntax or decoding implementation
is assumed beyond the indicated observations of the supplied byte slice. -/
structure FormatLaw (digest : List U8 → H) (decode : List U8 → core.result.Result (P × M) E) : Prop where
  hash : ∀ bytes, fmt.digest bytes ⦃ d => d = digest bytes.val ⦄
  parse : ∀ bytes, fmt.decode bytes ⦃ r => r = decode bytes.val ⦄
  digest_eq : ∀ a b, fmt.same_digest a b ⦃ yes => yes = true ↔ a = b ⦄
  metadata_eq : ∀ a b, fmt.same_metadata a b ⦃ yes => yes = true ↔ a = b ⦄

def observation (observed : Observation M H) : Descriptor H M :=
  ⟨observed.bytes.val, observed.digest, observed.metadata⟩

def Observes (digest : List U8 → H) (decode : List U8 → core.result.Result (P × M) E)
    (snapshot : List U8) (output : core.result.Result (Observation M H) E) : Prop :=
  match output with
  | .Ok row => Describes digest (parsed ∘ decode) snapshot (observation row)
  | .Err e => decode snapshot = .Err e

theorem observe_correct {digest : List U8 → H} {decode : List U8 → core.result.Result (P × M) E}
    (law : FormatLaw (fmt := fmt) digest decode) (snapshot : Slice U8) :
    observe fmt snapshot ⦃ r => Observes digest decode snapshot.val r ⦄ := by
  unfold observe
  apply Aeneas.Std.WP.spec_bind (law.parse snapshot)
  intro parsedRow evidence
  cases parsedRow with
  | Err e =>
    rw [Aeneas.Std.WP.spec_ok]
    exact evidence.symm
  | Ok pair =>
    rcases pair with ⟨pack, actualMetadata⟩
    apply Aeneas.Std.WP.spec_bind (law.hash snapshot)
    intro checksum eqHash
    rw [Aeneas.Std.WP.spec_ok]
    exact ⟨by simp [Slice.len, observation], eqHash, pack, by simp [← evidence, parsed, observation]⟩

def BoundOutcome (digest : List U8 → H) (decode : List U8 → core.result.Result (P × M) E)
    (snapshot : List U8) (expected : Descriptor H M) (outcome : ArtifactBinding P E) : Prop :=
  let inventory := expected.byteCount = snapshot.length ∧ expected.digest = digest snapshot
  match outcome with
  | .InventoryMismatch => ¬ inventory
  | .DecodeFailed e => inventory ∧ decode snapshot = .Err e
  | .MetadataMismatch => inventory ∧ ∃ pack m, decode snapshot = .Ok (pack, m) ∧ m ≠ expected.metadata
  | .Bound p => Binds digest (parsed ∘ decode) snapshot expected p

theorem bind_correct {digest : List U8 → H} {decode : List U8 → core.result.Result (P × M) E}
    (law : FormatLaw (fmt := fmt) digest decode) (snapshot : Slice U8)
    (size : Usize) (checksum : H) (metadata : M) :
    ontokiln.artifact.binding.bind fmt snapshot size checksum metadata ⦃ r =>
      BoundOutcome digest decode snapshot.val ⟨size.val, checksum, metadata⟩ r ⦄ := by
  unfold ontokiln.artifact.binding.bind
  dsimp only
  split
  · rename_i neq
    have h : snapshot.val.length ≠ size.val := by
      simpa [UScalar.eq_equiv, Slice.len] using neq
    rw [Aeneas.Std.WP.spec_ok]
    exact fun inventory => h inventory.1.symm
  · rename_i eq
    have sized : size.val = snapshot.val.length := by
      symm
      simpa using eq
    apply Aeneas.Std.WP.spec_bind (law.hash snapshot)
    intro actual hash
    apply Aeneas.Std.WP.spec_bind (law.digest_eq actual checksum)
    intro equal digestMatch
    cases equal with
    | false =>
      change (Result.ok ArtifactBinding.InventoryMismatch) ⦃ _ ⦄
      rw [Aeneas.Std.WP.spec_ok]
      intro both
      exact Bool.false_ne_true (digestMatch.mpr (hash.trans both.2.symm))
    | true =>
      have matched := (digestMatch.mp rfl).symm.trans hash
      simp only [ite_true]
      apply Aeneas.Std.WP.spec_bind (law.parse snapshot)
      intro parsedRow exactParse
      cases parsedRow with
      | Err error =>
        rw [Aeneas.Std.WP.spec_ok]
        exact ⟨⟨sized, matched⟩, exactParse.symm⟩
      | Ok pair =>
        rcases pair with ⟨pack, actualMetadata⟩
        apply Aeneas.Std.WP.spec_bind (law.metadata_eq actualMetadata metadata)
        intro agrees metadataMatch
        cases agrees with
        | false =>
          change (Result.ok ArtifactBinding.MetadataMismatch) ⦃ _ ⦄
          rw [Aeneas.Std.WP.spec_ok]
          exact ⟨⟨sized, matched⟩, pack, actualMetadata, exactParse.symm, fun same => Bool.false_ne_true (metadataMatch.mpr same)⟩
        | true =>
          simp only [ite_true]
          rw [Aeneas.Std.WP.spec_ok]
          have metaEq := metadataMatch.mp rfl
          exact ⟨sized, matched, by simp [← exactParse, parsed, metaEq]⟩

theorem bound_iff {digest : List U8 → H} {decode : List U8 → core.result.Result (P × M) E}
    (law : FormatLaw (fmt := fmt) digest decode) (snapshot : Slice U8)
    (size : Usize) (checksum : H) (metadata : M) (p : P) :
    ontokiln.artifact.binding.bind fmt snapshot size checksum metadata ⦃ r => r = .Bound p ↔
      Binds digest (parsed ∘ decode) snapshot.val ⟨size.val, checksum, metadata⟩ p ⦄ := by
  apply Aeneas.Std.WP.spec_mono (bind_correct law snapshot size checksum metadata)
  intro result facts
  cases result with
  | InventoryMismatch =>
    constructor
    · intro e; cases e
    · intro h; exact (facts ⟨h.1, h.2.1⟩).elim
  | DecodeFailed error =>
    constructor
    · intro e; cases e
    · intro h
      have q := h.2.2
      change parsed (decode snapshot.val) = some (p, metadata) at q
      rw [facts.2] at q
      cases q
  | MetadataMismatch =>
    constructor
    · intro e; cases e
    · intro h
      obtain ⟨_, p', actualMetadata, hp, different⟩ := facts
      have q := h.2.2
      change parsed (decode snapshot.val) = some (p, metadata) at q
      rw [hp] at q
      exact (different (congrArg Prod.snd (Option.some.inj q))).elim
  | Bound p' =>
    constructor
    · intro e
      cases e
      exact facts
    · intro h
      exact congrArg ArtifactBinding.Bound (congrArg Prod.fst (Option.some.inj (facts.2.2.symm.trans h.2.2)))

/-- info: 'ManifestBinding.Source.observe_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms observe_correct

/-- info: 'ManifestBinding.Source.bind_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bind_correct

/-- info: 'ManifestBinding.Source.bound_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms bound_iff

end ManifestBinding.Source
