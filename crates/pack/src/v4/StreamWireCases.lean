import crates.pack.src.v4.StreamWire

namespace StreamWire.Cases

theorem index_order : (layout.drop 9).take 3 = [.spo, .pos, .osp] := by decide

theorem widths :
    layout.map (width ⟨1, 9, 2, 65537, 3⟩) =
      [8, 8, 8, 8, 8, 16, 65537, 144, 2, 36, 36, 36, 80, 8, 3] := by decide

theorem exact_end : read [2] ([1, 2, 3] : List Nat) = none := by decide

theorem decode_budget : readWindows 65536 4096 = (61440, 4096) := by decide

end StreamWire.Cases
