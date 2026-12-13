import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ManifestRust
import src.engine.publication
import src.artifact.BindingProof

open Aeneas Aeneas.Std ontokiln.engine.publication
open scoped Aeneas

namespace Publication.Source

variable {P O S E : Type} {reader : Reader O P E} {marked : P → Bool}
    {openPack : P → O} {incomplete : E}

def result : core.result.Result P E → Except E P
  | .Ok p => .ok p
  | .Err e => .error e

structure Adapter (reader : Reader O P E) (marked : P → Bool) (openPack : P → O)
    (incomplete : E) : Prop where
  flag : ∀ p, reader.marked p ⦃ b => b = marked p ⦄
  init : ∀ p, reader.«initialize» p ⦃ r => r = openPack p ⦄
  error : reader.incomplete ⦃ e => e = incomplete ⦄

/-- Construct a reader for any marker, opening function and failure value. -/
theorem adapter_witness (mark : P → Bool) (start : P → O) (err : E) :
    ∃ gate : Reader O P E, Adapter gate mark start err := by
  refine ⟨⟨fun p => .ok (mark p), .ok err, fun p => .ok (start p)⟩, ?_, ?_, ?_⟩ <;> simp

theorem publish_correct (law : Adapter reader marked openPack incomplete)
    (candidate : core.result.Result P E) :
    publish reader candidate ⦃ r =>
      result r = expected marked openPack incomplete (result candidate) ⦄ := by
  unfold publish
  cases candidate with
  | Err => simp [result, expected]
  | Ok p =>
    apply Aeneas.Std.WP.spec_bind (law.flag p)
    intro b observed
    rw [observed]
    split
    · rename_i ready
      apply Aeneas.Std.WP.spec_bind (law.init p)
      intro o same
      simp [result, expected, same, ready]
    · rename_i failed
      apply Aeneas.Std.WP.spec_bind law.error
      intro e same
      simp [result, expected, same, failed]

theorem built_correct (law : Adapter reader marked openPack incomplete)
    (candidate : core.result.Result (P × S) E) :
    built reader candidate ⦃ r =>
      result r = match result candidate with
      | .error e => .error e
      | .ok (p,stats) => (expected marked openPack incomplete (.ok p)).map (·, stats) ⦄ := by
  unfold built
  cases candidate with
  | Err => simp [result]
  | Ok pair =>
    rcases pair with ⟨p,stats⟩
    apply Aeneas.Std.WP.spec_bind (publish_correct law (.Ok p))
    intro outcome h
    simp only [result] at h ⊢
    rw [← h]
    cases outcome <;> simp [Except.map]

theorem publish_closed (law : Adapter reader marked openPack incomplete)
    (candidate : core.result.Result P E) (complete : O → Prop)
    (producer : ∀ p, result candidate = .ok p → marked p = true → complete (openPack p)) :
    publish reader candidate ⦃ r => ∀ o, result r = .ok o → complete o ⦄ := by
  apply Aeneas.Std.WP.spec_mono (publish_correct law candidate)
  intro r h o published
  rw [h, publishes_iff] at published
  obtain ⟨p, ok, flag, rfl⟩ := published
  exact producer p ok flag

/-- A replacement Pack with unchanged metadata and missing inferred row.
    The gate alone accepts it. The raw loader has no original rule recipe. -/
theorem missing_entailment {reader : Reader (List Fact) (Bool × List Fact) Unit}
    (law : Adapter reader Prod.fst Prod.snd ()) :
    ∃ p, publish reader (.Ok p) ⦃ r => result r = .ok p.2 ∧ ¬closed p.2 ⦄ := by
  obtain ⟨p, admitted, missing⟩ := marker_insufficient
  refine ⟨p, ?_⟩
  apply Aeneas.Std.WP.spec_mono (publish_correct law (.Ok p))
  intro r h
  exact ⟨h.trans admitted, missing⟩

section
open ManifestBinding ManifestBinding.Source

/-- Compose the extracted Manifest comparison and publication gate. An
    authenticated original and a successful replacement cannot disagree on
    the resulting Engine unless the two distinct byte strings collide.
    This does not postulate injectivity of SHA-256. -/
theorem original_or_collision {F M H : Type} {digest : List U8 → H}
    {decode : List U8 → core.result.Result (P × M) E}
    {fmt : ontokiln.artifact.binding.Format F P M H E}
    (formatLaw : FormatLaw (fmt := fmt) digest decode)
    (readerLaw : Adapter reader marked openPack incomplete)
    (original received : Slice U8) (size : Usize) (checksum : H) (metadata : M) (pack : P)
    (trusted : Binds digest (parsed ∘ decode) original.val ⟨size.val, checksum, metadata⟩ pack) :
    ontokiln.artifact.binding.bind fmt received size checksum metadata ⦃ check =>
      ∀ p, check = .Bound p →
        publish reader (.Ok p) ⦃ r => ∀ o, result r = .ok o →
          (p = pack ∧ marked pack = true ∧ o = openPack pack) ∨
          (original.val ≠ received.val ∧ original.val.length = received.val.length ∧
            digest original.val = digest received.val) ⦄ ⦄ := by
  apply Aeneas.Std.WP.spec_mono (bind_correct formatLaw received size checksum metadata)
  intro check facts p bound
  subst check
  change Binds digest (parsed ∘ decode) received.val ⟨size.val, checksum, metadata⟩ p at facts
  apply Aeneas.Std.WP.spec_mono (publish_correct readerLaw (.Ok p))
  intro r stepEq o success
  rw [stepEq, publishes_iff] at success
  obtain ⟨q, input, flag, opened⟩ := success
  have same : p = q := Except.ok.inj input
  subst q
  by_cases eq : original.val = received.val
  · rw [eq] at trusted
    have exactPack : p = pack := congrArg Prod.fst (Option.some.inj (facts.2.2.symm.trans trusted.2.2))
    exact .inl ⟨exactPack, exactPack ▸ flag, by rw [← exactPack, opened]⟩
  · exact .inr ⟨eq, trusted.1.symm.trans facts.1, trusted.2.1.symm.trans facts.2.1⟩

end

open Lean in
run_cmd do
  for n in [``publish_correct, ``built_correct, ``publish_closed, ``missing_entailment, ``original_or_collision] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {a}"

end Publication.Source
