import DecisionRust
import src.engine.Cost

/-! K6. Preflight always checks the body. Decode always computes the file
digest. Each remaining check is required on exactly one path. As with P8
and P9, binding a digest to its bytes is an interface assumption. -/
namespace Cost.Read

theorem counterdomain : Captured.checkBody false = true := by decide
theorem counterbind : Captured.bindInput true false false = false := by decide

theorem domain (manifest : Bool) :
    Captured.checkBody manifest = !manifest := by
  cases manifest <;> decide

/-- Even a positive result in the other domain cannot mask a mismatch. -/
theorem binding (manifest bodyOK fileOK : Bool) :
    Captured.bindInput manifest bodyOK fileOK = sameInput manifest bodyOK fileOK := by
  cases manifest <;> cases bodyOK <;> cases fileOK <;> decide

/-- Both coverage and rejection for the actual optional observations. -/
theorem admission (manifest bodyOK fileOK counts exactEnd : Bool) :
    Captured.ioAccept counts
      (Captured.bindInput manifest (Captured.checkBody manifest && bodyOK)
        (manifest && fileOK)) exactEnd = true ↔
    counts ∧ sameInput manifest bodyOK fileOK ∧ exactEnd := by
  cases manifest <;> simp [domain, binding, Captured.ioAccept, sameInput, and_assoc]

/-- The large-file manifest loader releases the decoded Pack only after
both passes and comparison of the original metadata from the second pass.
The digest check and Pack validator are observed at their interfaces. -/
theorem manifest_delivery (inventory counts fileOK exactEnd packOK metadataOK : Bool) :
    Captured.ioManifestDelivery inventory counts fileOK exactEnd packOK metadataOK = true ↔
      inventory ∧ counts ∧ fileOK ∧ exactEnd ∧ packOK ∧ metadataOK := by
  simp [Captured.ioManifestDelivery, Captured.ioAccept, Captured.bindInput, and_assoc]

/-- Count each domain's header once per full-file hash. No second copy
of the entire file is charged. -/
theorem work_exact (manifest : Bool) (bytes : Nat) :
    bytes + (if manifest then 52 + bytes else 0) + (52 + bytes) +
      (if Captured.checkBody manifest then bytes else 0) = hashWork manifest bytes := by
  cases manifest <;> simp [domain, hashWork] <;> omega

theorem saved (manifest : Bool) (bytes : Nat) :
    hashWork manifest bytes + bytes ≤ 2 * (bytes + (52 + bytes)) := by
  unfold hashWork
  split <;> omega

end Cost.Read
