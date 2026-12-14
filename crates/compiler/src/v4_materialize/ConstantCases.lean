import crates.compiler.src.v4_materialize.constants

namespace RuleConstants.Cases

theorem all_positions :
    let cells := [[some "g", none, some "old", some "g"], [none, none, some "p", some "o"]]
    let add := needed ["old"] cells
    add "g" ∧ add "o" ∧ add "p" ∧ ¬ add "old" ∧ ¬ add "DEFAULT" ∧ ¬ add "?x" := by decide

end RuleConstants.Cases
