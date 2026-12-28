import DecisionRust
import crates.reasoner.src.v4.PublicOutput
import src.engine.Cost

/-! The extracted guard sees each serializer write before it changes the
private buffer. Allocation and serializer behavior are external premises.
The same Rust writer is used for SPARQL JSON and SHACL JSON. -/
namespace Cost.Output

def append (limit held chunk : Nat) : Option Nat :=
  if Captured.rejectOutput held chunk limit then none else some (held + chunk)

theorem append_exact (limit held chunk : Nat) (fits : held ≤ limit) :
    append limit held chunk = if outputFits (held + chunk) limit
      then some (held + chunk) else none := by
  unfold append Captured.rejectOutput outputFits
  by_cases h : held + chunk ≤ limit
  · have room : ¬chunk > limit - held := by omega
    simp [room, h]
  · have room : chunk > limit - held := by omega
    simp [room, h]

def writes (limit : Nat) (held : Nat) : List Nat → Option Nat
  | [] => some held
  | n :: ns => (append limit held n).bind (fun next => writes limit next ns)

theorem exact (limit held : Nat) (chunks : List Nat) (fits : held ≤ limit) :
    writes limit held chunks =
      if outputFits (held + chunks.sum) limit then some (held + chunks.sum) else none := by
  induction chunks generalizing held with
  | nil => simp [writes, outputFits, fits]
  | cons n ns ih =>
    rw [writes, append_exact limit held n fits]
    by_cases h : held + n ≤ limit
    · simp only [outputFits, decide_eq_true h, ite_true, Option.bind_some]
      rw [ih _ h]
      simp only [outputFits, List.sum_cons, Nat.add_assoc]
      rfl
    · have large : ¬held + (n + ns.sum) ≤ limit := by omega
      simp [outputFits, h, large]

theorem window_bound (held : Nat) :
    let offset := Captured.outputOffset held Captured.outputWindow
    offset < 4096 ∧ 0 < Captured.outputWindow - offset ∧ Captured.outputWindow - offset ≤ 4096 := by
  dsimp [Captured.outputOffset, Captured.outputWindow]
  have := Nat.mod_lt held (by decide : 0 < 4096)
  omega

theorem counteroutputedge : writes 17 0 [7, 10] = some 17 := by decide

/-- The source extractor pins the plan outside the row loop and a direct
slot lookup inside it. Column membership and the solution's indexed access
use the collection and SPARQL results library contracts. -/
def projection (keep : Nat → Bool) (columns : List Nat)
    (values : List (List (Option Nat))) : Nat × Nat × List (List (Nat × Nat)) :=
  let slots := Captured.publicSlots keep columns
  (columns.length, slots.length * values.length, values.map (PublicOutput.slotBindings slots))

theorem projection_exact (keep : Nat → Bool) (columns : List Nat)
    (values : List (List (Option Nat))) :
    (∀ index, Captured.publicSlotIndex index = index) ∧
    projection keep columns values =
      (columns.length, columns.length * values.length,
        PublicOutput.rows keep (values.map (PublicOutput.slotBindings (columns.map some)))) := by
  have plan : Captured.publicSlots keep columns = PublicOutput.selectSlots keep columns := rfl
  refine ⟨fun _ => rfl, ?_⟩
  unfold projection
  rw [plan]
  exact PublicOutput.project_batch_exact keep columns values

theorem counterpublicslot : Captured.publicSlotIndex 2 = 2 := by decide

end Cost.Output
