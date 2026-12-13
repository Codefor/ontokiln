import crates.compiler.src.v4_materialize.relation

open RuleRelation

theorem positions_in_order :
    expected Prod.fst 2 [(2,8),(9,1),(2,8),(2,0)] = [0,2,3] ∧
    expected Prod.snd 2 [(2,8),(9,1),(2,8),(2,0)] = [] := by decide
