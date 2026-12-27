import crates.reasoner.src.v4.GraphCatalog

namespace GraphCatalog.Cases

private def runs : List (Nat × List Bool) := [(1, [true]), (2, [false, true]),
  (3, [false]), (99, [true, false])]

theorem mixed_graph_views :
    directory 99 false runs = [1, 2] ∧ directory 99 true runs = [2, 3] := by decide

end GraphCatalog.Cases
