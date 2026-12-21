import src.delivery.Rebuild

namespace Rebuild.Cases

def sample : Snapshot Nat Nat Nat :=
  ⟨4, ["x", "y"], [(0, true, [0]), (1, true, [0, 1])]⟩

theorem accepts_self : required sample (some sample) = true := by decide
theorem build_failed : required sample none = false := by decide
theorem changed_metadata : required sample (some { sample with metadata := 5 }) = false := by decide
theorem changed_terms : required sample (some { sample with terms := ["x", "z"] }) = false := by decide
theorem last_source : required sample (some { sample with
    rows := [(0, true, [0]), (1, true, [1])] }) = false := by decide
theorem changed_order : required sample (some { sample with rows := sample.rows.reverse }) = false := by decide

end Rebuild.Cases
