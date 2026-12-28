import crates.pack.src.v4.DictionaryStream

namespace DictionaryStream.Cases

theorem ordered_terms :
    stream ([[195, 169], [65], [127, 0]] : List (List Nat)) = [195, 169, 65, 127, 0] ∧
    read [2, 1, 2] [195, 169, 65, 127, 0] = some [[195, 169], [65], [127, 0]] := by decide

theorem reject_wrong_section :
    read [2, 0] [1, 2] = (none : Option (List (List Nat))) ∧
    read [2] [1, 2, 3] = none ∧ read [3] [1, 2] = none := by decide

theorem utf8_offsets :
    ends 0 [2, 1, 2] = [2, 3, 5] ∧
    read (widths 0 [2, 3, 5]) ([195, 169, 65, 127, 0] : List Nat) =
      some [[195, 169], [65], [127, 0]] := by decide

end DictionaryStream.Cases
