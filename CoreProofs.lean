import Lean
import crates.pack.src.v4.matching
import crates.compiler.src.v4_materialize
import crates.pack.src.v4.dataset_union
import crates.pack.src.v4.Rdf
import crates.pack.src.v4.RdfRows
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
import tests.RdfVectors
import src.engine.RdfAnswers
import crates.compiler.src.v4_materialize.RdfLeast
import crates.compiler.src.v4_materialize.RdfRules
import crates.pack.src.v4.RdfCases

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

/- Native tests read the same immutable observations. Regenerate only after
reviewing a semantic change, as described in docs/rdf-reference.md. -/
#guard RDF.Vectors.vectors == include_str "tests/fixtures/rdf-reference.tsv"

/- Keep the reference evaluator independent. Inspect compiled imports so
even an indirect dependency through one of these modules fails the build.
RdfLeast and RdfRows are bridges and may depend on both sides. -/
open Lean in
run_cmd do
  let env ← getEnv
  let rdf := `crates.pack.src.v4.Rdf
  let rules := `crates.compiler.src.v4_materialize.RdfRules
  let answers := `src.engine.RdfAnswers
  for (name, allowed) in [(rdf, []), (rules, [rdf]), (answers, [rdf]),
      (`crates.pack.src.v4.RdfCases, [rdf]), (`tests.RdfVectors, [rules, answers])] do
    let some idx := env.header.moduleNames.findIdx? (· == name)
      | throwError "Missing reference module {name}"
    for dep in env.header.moduleData[idx]!.imports do
      unless dep.module == `Init || dep.module == `Std || allowed.contains dep.module do
        throwError "Unexpected reference dependency {name} → {dep.module}"
  for thm in [``RDF.check_exact, ``RDF.language_identity, ``RDF.views_partition,
      ``RDF.closure_union, ``RDF.sources_exact, ``RDF.quads_exact, ``RDF.union_exact,
      ``RDF.Rules.entails_model, ``RDF.Rules.evaluate_exact, ``RDF.Rules.equivalent,
      ``RDF.Rules.ground_refinement, ``RDF.Answers.values_exact,
      ``RDF.Answers.projection_count, ``RDF.Answers.min_count, ``RDF.Answers.preservation] do
    unless (env.find? thm).any (·.isTheorem) do throwError "Missing reference theorem {thm}"
    for ax in ← collectAxioms thm do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {ax} in {thm}"
