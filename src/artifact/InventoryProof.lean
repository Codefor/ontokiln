import DecisionRust
import src.artifact.binding
import src.engine.ContractDecisions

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

end CoreV4.AP05
