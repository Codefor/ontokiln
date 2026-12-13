import Lean.Util.CollectAxioms
import Lean.Elab.Command
import DatasetRust
import crates.reasoner.src.parameters.policy

open Aeneas Aeneas.Std ontokiln_reasoner.parameters
open scoped Aeneas

namespace Parameters.Source

def position : policy.Slot → Slot
  | .Term => .term
  | .Subject => .subject
  | .Iri => .iri

theorem position_correct (s : policy.Slot) (lit : Bool) :
    policy.accepts s lit ⦃ b => b = true ↔ accepts (position s) lit ⦄ := by
  cases s <;> cases lit <;> simp [position, accepts, policy.accepts]

theorem literal_correct (lang ty : Bool) :
    policy.literal_valid lang ty ⦃ b => b = true ↔ lang = false ∨ ty = false ⦄ := by
  cases lang <;> cases ty <;> simp [policy.literal_valid]

theorem consumed_correct (used supplied : Usize) :
    policy.consumed used supplied ⦃ b => b = true ↔ used.val = supplied.val ⦄ := by
  simp [policy.consumed]
  constructor <;> intro h <;> scalar_tac

variable {T D E B : Type}

private theorem widths (w : Usize) (rows : Slice (alloc.vec.Vec T)) (i : Usize) :
    policy.table_valid_loop w rows i ⦃ b => b = true ↔
      ∀ row ∈ rows.val.drop i.val, row.val.length = w.val ⦄ := by
  rw [policy.table_valid_loop.eq_def]
  dsimp only
  split
  · have inside : i.val < rows.val.length := by scalar_tac
    rw [List.drop_eq_getElem_cons inside]
    apply Aeneas.Std.WP.spec_bind (Slice.index_usize_spec rows i inside)
    intro row same
    rw [← same]
    split
    · have bad : row.val.length ≠ w.val := by scalar_tac
      simp [bad]
    · have good : row.val.length = w.val := by scalar_tac
      step as ⟨j, next⟩
      apply Aeneas.Std.WP.spec_mono (widths w rows j)
      intro b h
      simp [good, h, next]
  · have done : rows.val.length ≤ i.val := by scalar_tac
    simp [List.drop_of_length_le done]
termination_by rows.val.length - i.val
decreasing_by scalar_decr_tac

theorem table_correct (w d : Usize) (u : Bool) (rows : Slice (alloc.vec.Vec T)) :
    policy.table_valid w d u rows ⦃ b => b = true ↔
      tableValid w.val d.val u (rows.val.map fun row => row.val.length) ⦄ := by
  unfold policy.table_valid tableValid
  split
  · have zero : w.val = 0 := by scalar_tac
    simp [zero]
  · have pos : 0 < w.val := by scalar_tac
    split
    · have diff : d.val ≠ w.val := by scalar_tac
      simp [diff]
    · have eq : d.val = w.val := by scalar_tac
      cases u
      · simp
      · simpa [eq, pos] using widths w rows 0#usize

def result : core.result.Result D E → Except E D
  | .Ok d => .ok d
  | .Err e => .error e

/-- No assumptions on the binder's effect on the used-parameter set during
    a template visit. A caller-supplied table always leaves that set intact. -/
theorem fill_correct (api : policy.Values B D T E) (binder : B) (slot : D) (table : Option T)
    (empty : D → Bool) (parse : T → Except E D) (replace : D → Except E D) (conflict : E)
    (read : api.empty slot ⦃ b => b = empty slot ⦄) (error : api.conflict ⦃ e => e = conflict ⦄)
    (convert : ∀ t, api.parse t ⦃ r => result r = parse t ⦄)
    (visit : api.template binder slot ⦃ r => result r.1 = replace slot ⦄) :
    policy.fill api binder slot table ⦃ p =>
      result p.1 = bindValues empty parse replace conflict slot table ∧
      (table ≠ none → p.2 = binder) ⦄ := by
  unfold policy.fill
  cases table with
  | none =>
    apply Aeneas.Std.WP.spec_mono visit
    intro p h
    simp [bindValues, h]
  | some t =>
    apply Aeneas.Std.WP.spec_bind read
    intro b eq
    rw [eq]
    split
    · rename_i yes
      apply Aeneas.Std.WP.spec_bind (convert t)
      intro r h
      simp [bindValues, yes, h]
    · rename_i no
      apply Aeneas.Std.WP.spec_bind error
      intro e h
      simp [bindValues, no, result, h]

open Lean in
run_cmd do
  for n in [``position_correct, ``literal_correct, ``consumed_correct, ``table_correct, ``fill_correct] do
    for a in ← Lean.collectAxioms n do
      unless a ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "{n} uses unexpected axiom {a}"

end Parameters.Source
