import crates.compiler.src.v4.source_ids

namespace SourceIds.Cases

theorem empty_slot :
    let ds := [("z", [7,7]), ("empty", []), ("a", [8,7])]
    facts (numbered ds) = [(7,0),(7,0),(8,2),(7,2)] ∧
    occurrences ds = [("z",7),("z",7),("a",8),("a",7)] := by decide

end SourceIds.Cases
