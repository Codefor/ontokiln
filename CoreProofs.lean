import crates.pack.src.v4.matching
import crates.compiler.src.v4_materialize
import crates.pack.src.v4.dataset_union
import crates.pack.src.v4.compile_rows
import crates.pack.src.v4.frame
import crates.pack.src.v4.body

import crates.compiler.src.v4_materialize.binding
import crates.compiler.src.v4_materialize.bucket_key
import crates.compiler.src.v4_materialize.relation
import crates.compiler.src.v4_materialize.filters
import crates.compiler.src.v4_materialize.RuleCases
import crates.pack.src.v4.dictionary.Spec
import crates.compiler.src.v4.term_remap
import crates.compiler.src.v4.source_ids
import crates.compiler.src.v4.blank_scope.Spec
import crates.compiler.src.v4.blank_scope.Walk
import crates.pack.src.v4.wire_layout.Spec
import crates.reasoner.src.v4.dataset_route
import crates.reasoner.src.parameters.policy
import crates.reasoner.src.parameters.traversal
import src.query.request
import src.query.RequestCases
import src.shacl.constraints
import src.shacl.path
import src.shacl.budget
import src.shacl.report
import src.shacl.targets
import src.shacl.TargetCases
import src.engine.publication
import src.engine.isolation

import crates.compiler.src.ClosureCases
import crates.compiler.src.v4.RemapCases
import crates.compiler.src.v4.SourceCases
import crates.compiler.src.v4.blank_scope.LabelCases
import crates.compiler.src.v4.frozen_input.InputCases
import crates.compiler.src.v4_materialize.BindingCases
import crates.compiler.src.v4_materialize.FilterCases
import crates.compiler.src.v4_materialize.KeyCases
import crates.compiler.src.v4_materialize.RelationCases
import crates.pack.src.v4.FrameCases
import crates.pack.src.v4.IndexCases
import crates.pack.src.v4.MatchingCases
import crates.pack.src.v4.UnionCases
import crates.pack.src.v4.dictionary.DictionaryCases
import crates.pack.src.v4.wire_layout.SizeCases
import crates.reasoner.src.v4.DeliveryCases
import crates.reasoner.src.v4.MergeCases
import crates.reasoner.src.v4.RouteCases
import src.artifact.ManifestCases
import src.engine.IsolationCases
import src.engine.PublicationCases
import src.shacl.BudgetCases
import src.shacl.ConstraintCases
import src.shacl.ReportCases

/-! Fail CI if a public core theorem picks up additional axioms. -/

/-- info: 'PackMatching.rankKey_le_iff_atMost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PackMatching.rankKey_le_iff_atMost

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
