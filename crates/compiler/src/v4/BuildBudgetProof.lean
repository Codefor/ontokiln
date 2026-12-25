import DecisionRust
import crates.compiler.src.v4.BuildBudget

/-! K30. The captured compiler, materializer and Pack builder check before
the next validation window and propagate stop errors out of the producer.
The meanings of one allocator, library sort, or saturation call are external
to these gates. -/
namespace BuildBudget

theorem counternormalizebudget :
    Captured.normalizeDue 256 = true ∧ Captured.normalizeDue 255 = false := by decide

theorem countercompactbudget :
    Captured.compactDue 256 = true ∧ Captured.compactDue 255 = false := by decide

theorem counterwordreservation :
    Captured.reserveSourceWords 1 = true ∧ Captured.reserveSourceWords 2 = false := by decide

theorem normalize_window (completed : Nat) :
    Captured.normalizeDue completed = checksBefore completed := by rfl

theorem word_reservation (documents : Nat) :
    Captured.reserveSourceWords documents = reserveSingleSource documents := by
  cases documents with
  | zero => rfl
  | succ previous => cases previous <;> rfl

theorem compact_window (completed : Nat) :
    Captured.compactDue completed = checksBefore completed := by rfl

theorem pack_gate (materialized live : Bool) :
    Captured.proceedToPack materialized live = canPack materialized live := by rfl

theorem delivery_gate (complete live : Bool) :
    Captured.deliverBuild complete live = canDeliver complete live := by rfl

end BuildBudget
