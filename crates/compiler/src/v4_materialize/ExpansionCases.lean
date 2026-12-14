import crates.compiler.src.v4_materialize.expansion

namespace Expansion.Cases

theorem interleaved :
    let old := [("b",1), ("d",2), ("e",3)]
    let extra := [("a",4), ("c",5), ("z",6)]
    let words := ["a","b","c","d","e","z"]
    old.map (fun p => rank words p.1) = [1,3,4] ∧
    extra.map (fun p => rank words p.1) = [0,2,5] ∧
    old.map (fun p => rank words p.1) ≠ [0,1,2] := by decide

end Expansion.Cases
