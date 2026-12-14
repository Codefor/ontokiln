import crates.pack.src.v4.compile_rows

namespace CompileRows.Cases

theorem adjacent_ranges :
    rangeAt [0,2,2,3] [5,8,7] 0 = some [5,8] ∧
    rangeAt [0,2,2,3] [5,8,7] 1 = some [] ∧
    rangeAt [0,2,2,3] [5,8,7] 2 = some [7] ∧
    rangeAt [0,2,2,3] [5,8,7] 3 = none ∧
    rangeAt [0,4] [5,8,7] 0 = none ∧
    rangeAt [2,1] [5,8,7] 0 = none := by decide

theorem grouped_ranges :
    intervals [0,2,3,6] [0,2,1,0,1,3] 3 = some [[0,2],[1],[0,1,3]] ∧
    intervals [0,2,3] [0,2,1,0,1,3] 3 = none ∧
    intervals [0] ([] : List Nat) 0 = some [] := by decide

end CompileRows.Cases
