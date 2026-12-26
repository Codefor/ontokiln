import DecisionRust
import src.engine.Cost

/-! Cost of the Pack file adapter. The extracted Rust calls fix the field
order, WINDOW, chunk loop and terminal checks. Read/write, digest updates,
allocation and filesystem operations are trusted below their interfaces. -/
namespace Cost.Stream

theorem counterwindow : Captured.ioNext 65537 = 65536 := by decide
theorem counteraccept : Captured.ioAccept true false true = false := by decide
theorem countercolumn :
    Captured.ioColumnVisits false [false, true, false, false] = 2 ∧
    Captured.ioColumnVisits true [false, true] = 0 := by decide

/-- Probe the column iterator only while the writer can accept data.
The stored I/O result is supplied by the host writer. -/
theorem column_visits (failed : Bool) (writes : List Bool) :
    Captured.ioColumnVisits failed writes = columnVisits failed writes := by
  induction writes generalizing failed with
  | nil => cases failed <;> decide
  | cons next rest ih =>
    cases failed <;> cases next <;>
      simp [Captured.ioColumnVisits, Captured.ioColumnOpen, columnVisits, ih, List.takeWhile] <;> omega

theorem progress (left : Nat) (h : 0 < left) :
    Captured.ioNext left = sliceSize left ∧
    0 < Captured.ioNext left ∧ Captured.ioNext left ≤ window ∧
    left - Captured.ioNext left < left := by
  unfold Captured.ioNext Captured.ioWindow sliceSize window
  omega

/-- One successful append iteration. The drained prefix plus the live tail
and the remaining input represent the original byte sequence throughout. -/
theorem append {α : Type} (done buf input : List α)
    (room : buf.length < Captured.ioWindow) (more : input ≠ []) :
    let n := min input.length (Captured.ioWindow - buf.length)
    let next := buf ++ input.take n
    let rest := input.drop n
    let flush := next.length = Captured.ioWindow
    let sent := if flush then done ++ next else done
    let tail := if flush then [] else next
    sent ++ tail ++ rest = done ++ buf ++ input ∧
    next.length ≤ window ∧ tail.length < window ∧ rest.length < input.length := by
  have pos : 0 < input.length := List.length_pos_iff.mpr more
  dsimp only
  have same (n : Nat) : done ++ (buf ++ input.take n) ++ input.drop n = done ++ buf ++ input := by
    simp only [List.append_assoc, List.take_append_drop]
  split
  · rename_i full
    refine ⟨by rw [List.append_nil]; exact same _, ?_, ?_, ?_⟩ <;>
      simp only [List.length_append, List.length_take, List.length_drop, List.length_nil,
        Captured.ioWindow, window] at * <;> omega
  · rename_i unfilled
    refine ⟨same _, ?_, ?_, ?_⟩ <;>
      simp only [List.length_append, List.length_take, List.length_drop, Captured.ioWindow,
        window] at * <;> omega

/-- Independent of Q and R, including when a whole column is handed to the writer. -/
theorem save_bound (t d m live : Nat) (fits : live ≤ Captured.ioWindow) :
    (t+1)*8 + d + m + live ≤ saveScratch t d m := by
  unfold Captured.ioWindow at fits
  unfold saveScratch window
  omega

/-- The two passes are sequential. The three raw byte sections on decode
are the dictionary, bitmap and metadata. No second quad or index array. -/
theorem load_bound (t q d m : Nat) :
    max Captured.ioWindow ((t+1)*8 + d + (q + 7)/8 + m + Captured.ioWindow) =
      loadScratch t q d m := by
  unfold Captured.ioWindow loadScratch saveScratch window
  omega

theorem acceptance (counts digest endOK : Bool) :
    Captured.ioAccept counts digest endOK = admitStream counts digest endOK ∧
    (Captured.ioAccept counts digest endOK = true ↔ counts ∧ digest ∧ endOK) := by
  simp [Captured.ioAccept, admitStream, and_assoc]

end Cost.Stream
