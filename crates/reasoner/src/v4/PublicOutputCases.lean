import crates.reasoner.src.v4.PublicOutput

namespace PublicOutput.Cases

private def keep (column : Nat) := column == 1
private def width (fields : List (Nat × Nat)) := (fields.map Prod.snd).sum

theorem positional_unbound :
    slotBindings (selectSlots (· != 2) [1, 2, 3, 4]) [some 10, some 300, none, some 40] =
      [(1, 10), (4, 40)] := by decide

theorem hidden_and_duplicate_rows :
    rows keep [[(1, 10), (2, 300)], [], [(1, 10), (2, 300)]] =
      [[(1, 10)], [], [(1, 10)]] := by decide

theorem exact_public_bytes :
    deliver 85 70 5 width keep [[(1, 10), (2, 311)]] = some 85 ∧
    deliver 84 70 5 width keep [[(1, 10), (2, 311)]] = none := by decide

theorem single_projection_plan :
    projectBatch (· != 2) [1, 2, 3, 4]
      [[some 10, some 200, none, some 40], [some 10, none, none, some 40], []] =
      (4, 12, [[(1, 10), (4, 40)], [(1, 10), (4, 40)], []]) := by decide

end PublicOutput.Cases
