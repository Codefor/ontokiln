import ApiRust

namespace Api

theorem build_path : extracted.prepare = true ∧ extracted.materialize = true := by decide
theorem save_path : extracted.save = true := by decide
theorem load_path : extracted.load = true := by decide
theorem query_path : extracted.query = true ∧ extracted.dataset = true := by decide
theorem derived_path : extracted.derived = true ∧ extracted.dataset = true := by decide
theorem validation_path : extracted.validate = true := by decide

end Api
