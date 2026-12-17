import crates.pack.src.v4.transfer

namespace RowTransfer.Cases

theorem whole_rows :
    let a := ([1,0,2,3], true, [0,2])
    let b := ([0,0,2,3], true, [1])
    let c := ([1,0,2,3], false, [])
    ordered Prod.fst [a,b,c] [b,c,a] ∧ ¬ ordered Prod.fst [a,b,c] [a,b,c] ∧
    ¬ ordered Prod.fst [a,b,c] [(b.1,true,[0,2]),c,(a.1,true,[1])] := by unfold ordered; decide

theorem columns :
    payload [4,9] [1] [0,2,2] [0,1] = ([4,9], [1], [0,2,2], [0,1]) ∧
    payload [4,9] [1] [0,2,2] [0,1] ≠ payload [4,9] [2] [0,2,2] [0,1] := by decide

end RowTransfer.Cases
