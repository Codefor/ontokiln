import PackMatching
import Materialization
import DatasetUnion

/-! Fail CI if a public core theorem picks up additional axioms. -/

/-- info: 'PackMatching.matchingAll_perm_fullScan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackMatching.matchingAll_perm_fullScan

/-- info: 'PackMatching.matchingAll_no_duplicate_ids' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackMatching.matchingAll_no_duplicate_ids

/-- info: 'PackMatching.matchingAll_exhausts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackMatching.matchingAll_exhausts

/-- info: 'Materialization.round_eq_naive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Materialization.round_eq_naive

/-- info: 'Materialization.materialize_returns_least_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Materialization.materialize_returns_least_closure

/-- info: 'DatasetUnion.unionTriples_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DatasetUnion.unionTriples_correct
