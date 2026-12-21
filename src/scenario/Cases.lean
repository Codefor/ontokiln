import src.scenario.Check

/-! Small independent expectations. Neither the world generator nor the
summary checker constructs the reports. -/
namespace Scenario.Cases

private def low : World := [("tier", "a")]
private def high : World := [("tier", "b")]
private def axes : List Axis := [⟨"tier", ["a", "b"], none⟩]
private def problem : Problem :=
  ⟨axes, fun w => if w = high then ["x", "x", "y"] else ["x"], false⟩

-- x is certain AND sensitive. y is possible. Report order and bag order
-- differ from the declaration, but the indices refer to the reported order.
private def x : Claim := ⟨"x", 1, 2, true, [⟨"tier", 1, 0⟩]⟩
private def y : Claim := ⟨"y", 0, 1, false, [⟨"tier", 0, 1⟩]⟩
private def sample : Report :=
  ⟨[(high, ["y", "x", "x"]), (low, ["x"])], [x, y], ["tier"], ["tier"], none⟩

theorem attainable : Correct problem sample := by
  rw [← check_iff]
  decide +kernel

theorem falseCertainty : ¬ Correct problem {sample with rows := [x, {y with certain := true}]} := by
  rw [← check_iff]
  decide +kernel

theorem missedMultiplicity : ¬ Correct problem {sample with rows := [{x with witnesses := []}, y]} := by
  rw [← check_iff]
  decide +kernel

-- A self-consistent single-world answer cannot certify an unconstrained axis.
private def partialAnswer : Report :=
  ⟨[(low, ["x"])], [⟨"x", 1, 1, true, []⟩], ["tier"], [], none⟩

theorem omission : ¬ Correct problem partialAnswer := by
  rw [← check_iff]
  decide +kernel

end Scenario.Cases
