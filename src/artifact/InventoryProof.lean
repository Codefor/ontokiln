import DecisionRust
import src.artifact.binding
import src.engine.ContractDecisions
import src.artifact.StreamBinding

namespace CoreV4.AP05

theorem inventory (bytes digits : Nat) (lower : Bool) :
    Captured.inventory bytes digits lower = ContractDecisions.inventory bytes digits lower := by
  simp [Captured.inventory, Captured.hex, ContractDecisions.inventory]

theorem metadata (keys : Bool) (semantics profile : String) (complete tree fingerprint : Bool) :
    Captured.metadata keys semantics profile complete tree fingerprint = true ↔
      keys = true ∧ semantics = "rdf-dataset-union/v1" ∧ profile ≠ "" ∧ complete = true ∧
      tree = true ∧ fingerprint = true := by
  simp [Captured.metadata, and_assoc]

theorem producer (format : Nat) (obj : Bool) (api : String) (v : Option Nat)
    (name revision kernel : Bool) :
    (Captured.version format && Captured.compiler obj api v name revision kernel) = true ↔
      format = 4 ∧ obj = true ∧ api = "ontokiln-core/v4" ∧ v = some 4 ∧
      name = true ∧ revision = true ∧ kernel = true := by
  simp [Captured.version, Captured.compiler, and_assoc]

theorem document (id fmt : String) (seen : List String) (hashOK keys : Bool) :
    Captured.doc id fmt seen hashOK keys = true ↔
      id ≠ "" ∧ id ∉ seen ∧ fmt ≠ "" ∧ hashOK = true ∧ keys = true := by
  simp [Captured.doc, and_assoc]

/-- The public reader passes P9 exactly the bytes read and the unsimplified
metadata. Success requires both the binding relation of P9 and E1's mark.
Even an arbitrary decoder is allowed. Equal digests do not imply equal data. -/
theorem deliver {B M H P : Type} [DecidableEq M] [DecidableEq H]
    (bytes : List B) (hash : List B → H) (decode : List B → Option (P × M))
    (manifest : ManifestBinding.Descriptor H M) (marked : P → Bool) (p : P) :
    Captured.publish bytes.length manifest.byteCount (decide (hash bytes = manifest.digest))
      (decode bytes) manifest.metadata marked = some p ↔
    ManifestBinding.Binds hash decode bytes manifest p ∧ marked p = true := by
  unfold Captured.publish Captured.mismatch ManifestBinding.Binds
  cases decode bytes with
  | none => simp
  | some pair =>
    obtain ⟨candidate, observed⟩ := pair
    simp only [Option.bind_some]
    split
    · simp_all <;> grind
    · split
      · split <;> simp_all <;> grind
      · simp_all <;> grind

theorem counter05 : Captured.inventory 0 64 true = false := by decide

open ManifestBinding ManifestBinding.Stream

/-- The decoder itself supplies the body bytes used for the full digest and
the raw metadata. Preflight, exact EOF and an unchanged prefix are separate
requirements. The header is retained from preflight. No hash injectivity
or guarantee that the path stays bound to one file is required. -/
theorem stream_bound {B H M P : Type} [DecidableEq H] [DecidableEq M]
    (hash : List B → H) (parse : List B → Option (P × M))
    (header body : List B) (expected : Descriptor H M) (pack : P)
    (preflight counts exactEnd : Bool) :
    (if Captured.ioManifestDelivery
          (preflight && decide (expected.byteCount = (header ++ body).length))
          counts (decide (expected.digest = hash (header ++ body))) exactEnd
          (parse body).isSome (decide ((parse body).map Prod.snd = some expected.metadata))
      then (parse body).map Prod.fst else none) = some pack ↔
    preflight = true ∧ counts = true ∧ exactEnd = true ∧
      load hash parse header body expected = some pack := by
  rw [load_binds]
  cases parsed : parse body with
  | none =>
    simp [Captured.ioManifestDelivery, Captured.ioAccept, Captured.bindInput, Binds, parsed]
  | some pair =>
    rcases pair with ⟨p, m⟩
    simp only [Captured.ioManifestDelivery, Captured.ioAccept, Captured.bindInput,
      Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, Binds,
      List.drop_left, parsed, Option.isSome_some, Option.map_some]
    by_cases good : preflight = true ∧ counts = true ∧ exactEnd = true ∧
        expected.byteCount = (header ++ body).length ∧ expected.digest = hash (header ++ body) ∧
        m = expected.metadata
    · rcases good with ⟨a, b, c, d, e, f⟩
      simp [a, b, c, d, e, f]
    · simp [Bool.and_eq_true, and_assoc, and_left_comm, and_comm] at good ⊢

end CoreV4.AP05
