import crates.reasoner.src.v4.PublicOutputCases
import crates.compiler.src.v4_materialize.governed.DependenciesCases
import crates.pack.src.v4.DictionaryStreamCases
import crates.reasoner.src.v4.GraphCatalogCases
import src.query.AdmissionCases
import src.engine.CostCases
import Lean
import src.engine.ProductCases
import src.scenario.Cases
import src.scenario.Inputs
import examples.DerivationCases
import examples.Derivation.Indexed
import crates.pack.src.v4.matching
import crates.compiler.src.v4_materialize
import crates.pack.src.v4.dataset_union
import crates.pack.src.v4.IterationCases
import crates.pack.src.v4.Rdf
import crates.pack.src.v4.RdfRows
import crates.pack.src.v4.RdfDelivery
import crates.pack.src.v4.compile_rows
import crates.compiler.src.v4_materialize.ConstantCases
import crates.pack.src.v4.TransferCases
import crates.pack.src.v4.CompileRowsCases
import crates.pack.src.v4.RdfColumns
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
import crates.compiler.src.v4_materialize.ExpansionCases
import crates.compiler.src.v4.SourceCases
import crates.compiler.src.v4.BatchCases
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
import src.shacl.PairReport
import src.query.DerivedCases
import src.query.ConstructCases
import src.query.ConstructReadCases
import src.query.ConstructScopeCases
import src.query.ConstructChainCases
import src.query.MixedChain
import src.query.MixedCases
import crates.pack.src.v4.IdentityCases
import crates.pack.src.v4.WireCases
import src.shacl.PathValueCases
import src.shacl.PathPlanCases
import src.shacl.ValidationCases
import src.shacl.BatchCases
import src.shacl.RdfNested
import src.shacl.NestedCases
import src.shacl.ComposedCases
import src.shacl.ResultCases
import crates.reasoner.src.v4.AlgebraCases
import crates.reasoner.src.v4.ProbeCases
import crates.compiler.src.v4_materialize.DatalogCases
import tests.KernelVectors
import src.engine.Reference
import src.engine.ManifestDelivery
import crates.pack.src.v4.RdfWire
import crates.pack.src.v4.RdfImage
import src.shacl.RdfValidation
import src.shacl.RdfPath
import src.query.Derived
import crates.reasoner.src.v4.Algebra
import crates.compiler.src.v4_materialize.Profiles
import crates.compiler.src.v4_materialize.Datalog
import crates.compiler.src.v4_materialize.RdfSubstitution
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

#guard RDF.Vectors.wires == include_str "tests/fixtures/rdf-wire.tsv"
#guard RDF.KernelVectors.vectors == include_str "tests/fixtures/kernel-reference.tsv"
#guard RDF.KernelVectors.profiles == include_str "tests/fixtures/profile-reference.tsv"

/- Keep the reference evaluator independent. Inspect compiled imports so
even an indirect dependency through one of these modules fails the build.
RdfLeast and RdfRows are bridges and may depend on both sides. -/
open Lean in
run_cmd do
  let env ← getEnv
  for (name, allowed) in [
      (`src.engine.Product, [`src.engine.Reference, `src.engine.RdfAnswers, `examples.Derivation]),
      (`src.engine.Control, []),
      (`src.engine.Analysis, [`src.engine.Control, `src.scenario.Inputs, `src.diff]),
      (`src.engine.ReadContract, [`src.engine.Product, `src.engine.Control]),
      (`src.diff, []),
      (`src.engine.ProductCases, [`src.engine.ReadContract, `src.engine.Analysis]),
      (`src.scenario.Contract, []),
      (`src.scenario.Check, [`src.scenario.Contract]),
      (`src.scenario.Inputs, [`src.scenario.Check]),
      (`src.scenario.Cases, [`src.scenario.Check]),
      (`examples.Derivation, [`crates.compiler.src.v4_materialize.Datalog]),
      (`examples.Derivation.Indexed, [`examples.Derivation]),
      (`examples.Derivation.Profiles, [`crates.compiler.src.v4_materialize.Profiles]),
      (`examples.DerivationCases, [`examples.Derivation, `examples.Derivation.Profiles]),
      (`crates.pack.src.v4.Iteration, []),
      (`crates.pack.src.v4.IterationCases, [`crates.pack.src.v4.Iteration]),
      (`crates.pack.src.v4.Rdf, []),
      (`crates.pack.src.v4.RdfCases, [`crates.pack.src.v4.Rdf]),
      (`crates.compiler.src.v4_materialize.RdfRules, [`crates.pack.src.v4.Rdf]),
      (`src.engine.RdfAnswers, [`crates.pack.src.v4.Rdf]),
      (`crates.compiler.src.v4_materialize.Datalog, [`crates.compiler.src.v4_materialize.RdfRules]),
      (`crates.compiler.src.v4_materialize.RdfSubstitution, [`crates.compiler.src.v4_materialize.Datalog]),
      (`crates.compiler.src.v4_materialize.Profiles, [`crates.compiler.src.v4_materialize.Datalog]),
      (`crates.reasoner.src.v4.Algebra, [`crates.pack.src.v4.Rdf]),
      (`src.query.Derived, [`crates.reasoner.src.v4.Algebra]),
      (`src.query.Construct, [`src.query.Derived]),
      (`src.query.ConstructCases, [`src.query.Construct]),
      (`src.query.ConstructRead, [`src.query.Construct]),
      (`src.query.ConstructReadCases, [`src.query.ConstructRead]),
      (`src.query.ConstructScope, [`src.query.ConstructRead]),
      (`src.query.ConstructScopeCases, [`src.query.ConstructScope]),
      (`src.query.ConstructChain, [`src.query.ConstructScope]),
      (`src.query.ConstructChainCases, [`src.query.ConstructChain]),
      (`src.query.Mixed, [`src.query.ConstructScope]),
      (`src.query.MixedChain, [`src.query.Mixed, `src.query.ConstructChain]),
      (`src.query.MixedCases, [`src.query.Mixed]),
      (`src.shacl.RdfPath, [`crates.compiler.src.v4_materialize.RdfRules]),
      (`src.shacl.RdfValidation, [`src.shacl.RdfPath, `crates.reasoner.src.v4.Algebra]),
      (`src.engine.ManifestDelivery, [`src.engine.Reference, `src.engine.publication,
         `src.artifact.binding, `crates.pack.src.v4.RdfIdentity, `crates.pack.src.v4.body,
         `crates.pack.src.v4.wire_layout.Spec]),
      (`src.engine.Reference, [`crates.compiler.src.v4_materialize.Datalog, `crates.pack.src.v4.RdfImage, `src.query.Derived, `src.shacl.RdfValidation]),
      (`crates.pack.src.v4.RdfImage, [`crates.pack.src.v4.Rdf]),
      (`crates.pack.src.v4.RdfWire, [`crates.pack.src.v4.RdfImage]),
      (`crates.compiler.src.v4_materialize.DatalogCases, [`crates.compiler.src.v4_materialize.Datalog]),
      (`crates.reasoner.src.v4.Probes, [`crates.reasoner.src.v4.Algebra]),
      (`crates.reasoner.src.v4.ProbeCases, [`crates.reasoner.src.v4.Probes]),
      (`crates.reasoner.src.v4.AlgebraCases, [`crates.reasoner.src.v4.Algebra]),
      (`src.shacl.ValidationCases, [`src.shacl.RdfValidation]),
      (`src.shacl.ResultCases, [`src.shacl.RdfValidation]),
      (`src.shacl.PairReport, [`src.shacl.RdfBatch, `src.shacl.report]),
      (`src.shacl.RdfBatch, [`src.shacl.RdfValidation]),
      (`src.shacl.BatchCases, [`src.shacl.RdfBatch]),
      (`src.shacl.RdfNested, [`src.shacl.RdfValidation, `src.shacl.budget]),
      (`src.shacl.RdfComposed, [`src.shacl.RdfNested]),
      (`src.shacl.ComposedCases, [`src.shacl.RdfComposed]),
      (`src.shacl.NestedCases, [`src.shacl.RdfNested]),
      (`src.shacl.PathValueCases, [`src.shacl.RdfPath]),
      (`src.shacl.PathPlanCases, [`src.shacl.path]),
      (`crates.pack.src.v4.RdfIdentity, [`crates.pack.src.v4.RdfWire]),
      (`crates.pack.src.v4.IdentityCases, [`crates.pack.src.v4.RdfIdentity]),
      (`crates.pack.src.v4.WireCases, [`crates.pack.src.v4.RdfWire]),
      (`src.query.DerivedCases, [`src.query.Derived]),
      (`tests.KernelVectors, [`src.engine.Reference, `crates.compiler.src.v4_materialize.Profiles]),
      (`tests.RdfVectors, [`tests.KernelVectors, `crates.compiler.src.v4_materialize.Datalog, `crates.pack.src.v4.RdfWire, `src.engine.RdfAnswers])] do
    let some idx := env.header.moduleNames.findIdx? (· == name)
      | throwError "Missing reference module {name}"
    for dep in env.header.moduleData[idx]!.imports do
      unless dep.module == `Init || dep.module == `Std || allowed.contains dep.module do
        throwError "Unexpected reference dependency {name} → {dep.module}"
  -- The public product inventory is deliberately distinct from the set of
  -- production extraction obligations. Missing model theorems fail the build.
  let mut product : List Name := []
  for row in (include_str "scripts/product-api.tsv").splitOn "\n" do
    if row.isEmpty || row.startsWith "#" then continue
    let [key, _, _, _, _, names] := row.splitOn "\t" | throwError "Invalid product row {row}"
    for name in names.splitOn "," do
      if name.isEmpty then throwError "No theorem for {key}"
      product := name.toName :: product
  if product.isEmpty then throwError "No product obligations"
  for thm in product ++ [
      ``RDF.Product.Sample.accepted, ``RDF.Product.Sample.kept, ``RDF.Product.Sample.withdrawn,
      ``RDF.Product.Sample.changed_ownership, ``RDF.Product.Sample.missing_duplicate,
      ``RDF.Product.Sample.stopped, ``RDF.Product.Sample.owned, ``RDF.Product.Sample.violation,
      ``RDF.Product.Sample.overlay, ``RDF.Product.Sample.retained_after_promotion,
      ``RDF.Product.Sample.invalid_program, ``RDF.Product.Sample.inputs, ``RDF.Product.Sample.noPartial,
      ``Scenario.check_iff, ``Scenario.certify_iff,
      ``Scenario.least_inputs, ``Scenario.summary_sound,
      ``Scenario.Cases.attainable, ``Scenario.Cases.falseCertainty,
      ``Scenario.Cases.missedMultiplicity, ``Scenario.Cases.omission,
      ``RDF.Replay.accepted_entails, ``RDF.Replay.accepted_in_build, ``RDF.Replay.accepted_scope,
      ``RDF.Replay.accepted_trace, ``RDF.ReplayCases.indexed_trace,
      ``RDF.Replay.indexed_entails, ``RDF.Replay.indexed_trace, ``RDF.Replay.indexed_offsets,
      ``RDF.Replay.checkRows_exact, ``RDF.Replay.checkRows_invalid,
      ``RDF.ReplayCases.two_paths, ``RDF.ReplayCases.chained,
      ``RDF.ReplayCases.wire_templates, ``RDF.ReplayCases.mixed_profile,
      ``RDF.ReplayCases.no_shortcuts, ``RDF.ReplayCases.identities,
      ``RDF.check_exact, ``RDF.language_identity,
      ``RDF.views_partition, ``RDF.closure_union,
      ``RDF.mem_distinct, ``RDF.distinct_nodup, ``RDF.quads_exact,
      ``RDF.union_exact, ``RDF.sources_exact,
      ``RDF.Examples.position_cases, ``RDF.Examples.term_cases,
      ``RDF.Examples.separate_occurrences, ``RDF.Examples.view_cases,
      ``RDF.Examples.logical_views, ``RDF.Examples.named_only,
      ``RDF.Rules.entails_model, ``RDF.Rules.evaluate_exact,
      ``RDF.Rules.equivalent,
      ``RDF.Answers.values_exact, ``RDF.Answers.projection_count,
      ``RDF.Answers.min_count, ``RDF.Answers.preservation,
      ``PackMatching.Delivery.faithful, ``PackMatching.Delivery.graph,
      ``PackMatching.Delivery.visible_rows, ``PackMatching.Delivery.coordinates_for,
      ``PackMatching.Delivery.query_perm, ``PackMatching.Delivery.path_perm,
      ``RDF.Datalog.assignments_exact, ``RDF.Datalog.instances_exact,
      ``RDF.Datalog.models_exact, ``RDF.Datalog.closure_exact,
      ``RDF.Datalog.consequence_inside, ``RDF.Datalog.consequence_model,
      ``RDF.Datalog.rejection_exact, ``RDF.Datalog.build_exact,
      ``RDF.Profiles.disabled,
      ``RDF.Algebra.compatible_iff, ``RDF.Algebra.join_exact,
      ``RDF.Algebra.multiplicity, ``RDF.Algebra.minus_exact,
      ``RDF.Algebra.optional_unmatched, ``RDF.Algebra.projection_size,
      ``RDF.Algebra.distinct_exact, ``RDF.Algebra.named_isolation,
      ``RDF.Algebra.named_exact, ``RDF.Algebra.names_exact, ``RDF.Algebra.answers_perm,
      ``RDF.Algebra.bindings_perm, ``RDF.Algebra.default_filter, ``RDF.Algebra.named_filter,
      ``RDF.Derived.request_exact, ``RDF.Derived.isolation,
      ``RDF.Fresh.split_name, ``RDF.Fresh.identity, ``RDF.Fresh.inverse,
      ``RDF.Fresh.keep_prior, ``RDF.Fresh.indices, ``RDF.Fresh.construct_perm,
      ``RDF.Fresh.distinct_map, ``RDF.Fresh.keep_named, ``RDF.Fresh.observe,
      ``RDF.FreshReadCases.follow_link,
      ``RDF.Fresh.keep_term, ``RDF.Fresh.statement_map, ``RDF.Fresh.resolve_other,
      ``RDF.Fresh.available, ``RDF.Fresh.current, ``RDF.Fresh.later,
      ``RDF.Fresh.injective, ``RDF.Fresh.counts, ``RDF.Fresh.read_aligned,
      ``RDF.Fresh.advance, ``RDF.Fresh.chain, ``RDF.Fresh.as_steps,
      ``RDF.Derived.map_perm, ``RDF.Mixed.select_exact, ``RDF.Mixed.advance,
      ``RDF.Mixed.chain, ``RDF.Mixed.as_steps, ``RDF.MixedCases.admissible,
      ``RDF.MixedCases.linked, ``RDF.MixedCases.reject_bad_row, ``RDF.MixedCases.reject_capture,
      ``RDF.ScopeCases.two_generations, ``RDF.ScopeCases.reserves_scopes,
      ``RDF.ScopeCases.no_reuse, ``RDF.ScopeCases.no_named_collision,
      ``RDF.ScopeCases.no_bound_collision, ``RDF.ChainCases.keep_history,
      ``RDF.FreshCases.rename_scope, ``RDF.DerivedCases.fresh_nodes,
      ``RDF.Paths.reachable_exact, ``RDF.Paths.compose_exact,
      ``RDF.Paths.values_exact, ``RDF.Paths.star_exact,
      ``RDF.Paths.zero_step, ``RDF.Paths.orient_exact,
      ``RDF.Paths.orient_ready, ``RDF.Paths.nativeSteps_exact, ``RDF.PathValueCases.mixed_vector,
      ``RDF.Validation.graphSiblings_exact, ``RDF.Validation.graphSiblings_off,
      ``RDF.Validation.orderedSiblings_exact, ``RDF.Validation.orderedSiblings_unique,
      ``RDF.ValidationCases.sibling_parents, ``RDF.ValidationCases.sibling_order,
      ``RDF.Paths.edges_exact, ``RDF.Paths.orient_values,
      ``RDF.Validation.qualifies_failure, ``RDF.Validation.siblings_exact, ``RDF.Validation.failure_aborts,
      ``RDF.Validation.disabled, ``RDF.Validation.focus_override,
      ``RDF.Validation.cardinality_exact,
      ``RDF.Validation.PairReport.ordered_exact, ``RDF.Validation.PairReport.unequal_exact,
      ``RDF.Validation.PairReport.projection_loses_pair,
      ``RDF.Delivery.layout_valid, ``RDF.Delivery.layout_bytes, ``RDF.Delivery.layout_size,
      ``RDF.Delivery.load_iff, ``RDF.Delivery.IntegerCase.materialized,
      ``RDF.Delivery.IntegerCase.built, ``RDF.Delivery.IntegerCase.decoded,
      ``RDF.Delivery.IntegerCase.answers, ``RDF.Delivery.IntegerCase.delivery,
      ``RDF.Delivery.IntegerCase.replacement,
      ``RDF.Reference.delivered_views, ``RDF.Reference.delivered_sources,
      ``RDF.Reference.delivered_quads, ``RDF.Reference.delivered_answers,
      ``SourceIds.Cases.empty_slot, ``later_shared_spelling,
      ``RuleConstants.Cases.all_positions, ``RowTransfer.Cases.whole_rows, ``RowTransfer.Cases.columns,
      ``CompileRows.Cases.grouped_ranges, ``Expansion.Cases.interleaved,
      ``CompileRows.unique_keys, ``CompileRows.source_slice, ``CompileRows.Cases.adjacent_ranges,
      ``RDF.Image.tables_cover, ``RDF.Image.roundtrip,
      ``RDF.Image.snapshot_exact, ``RDF.Image.observations,
      ``RDF.Wire.number_le, ``RDF.Wire.le_length,
      ``RDF.Wire.unframe_exact,
      ``RDF.DatalogCases.both_guards, ``RDF.DatalogCases.range_restricted,
      ``RDF.DatalogCases.head_only_term, ``RDF.DatalogCases.bad_after_closure,
      ``RDF.AlgebraCases.minus_disjoint, ``RDF.AlgebraCases.bag_count,
      ``RDF.AlgebraCases.unbound, ``RDF.AlgebraCases.catalog_views,
      ``RDF.AlgebraCases.mixed_graphs, ``RDF.AlgebraCases.graph_correlation,
      ``RDF.AlgebraCases.constant_columns, ``RDF.AlgebraCases.constant_graph,
      ``RDF.AlgebraCases.repeated_slot,
      ``RDF.Algebra.probe_exact, ``RDF.Algebra.nested_exact, ``RDF.Algebra.overlay_exact,
      ``Iteration.split, ``Iteration.resume, ``Iteration.Cases.complete, ``Iteration.Cases.paused,
      ``RDF.ProbeCases.narrowed, ``RDF.ProbeCases.dependent_join, ``RDF.ProbeCases.overlay_scope,
      ``RDF.Algebra.enumeration_iff, ``RDF.ProbeCases.enumeration,
      ``RDF.ResultCases.term_pairs, ``RDF.ValidationCases.child_identity, ``RDF.ValidationCases.sibling_failure,
      ``RDF.Validation.identity, ``RDF.Validation.qualified_failure, ``RDF.Validation.shape_failure,
      ``RDF.Validation.report_failure, ``RDF.Validation.report_trace,
      ``RDF.ComposedCases.mixed, ``RDF.ComposedCases.replay, ``RDF.ComposedCases.exact_limits, ``RDF.ComposedCases.unwind,
      ``RDF.NestedCases.property_rows, ``RDF.NestedCases.property_error,
      ``RDF.NestedCases.named_child, ``RDF.NestedCases.repeated_child, ``RDF.NestedCases.later_failure,
      ``RDF.BatchCases.separate, ``RDF.BatchCases.late_error, ``RDF.BatchCases.scheduled,
      ``RDF.PathValueCases.absent_focus, ``RDF.PathValueCases.composite,
      ``RDF.PathValueCases.inverse_order,
      ``ShapePath.readPlan_exact, ``ShapePath.PlanCases.memoized,
      ``ShapePath.readNullable_exact, ``ShapePath.PlanCases.nullable,
      ``Constraints.nativePredicate_exact, ``Constraints.replayCustom_exact,
      ``Request.tokenView_exact, ``Request.pathEdits_acc,
      ``Request.appendBinding_exact, ``Request.readSlot_exact,
      ``RDF.WireCases.byte_boundary,
      ``RDF.Identity.agrees_iff, ``RDF.Identity.replay_exact, ``RDF.Identity.wire_offsets,
      ``RDF.Identity.unpack_exact, ``RDF.IdentityCases.term_identity, ``RDF.IdentityCases.document_order,
      ``RDF.IdentityCases.word_bytes, ``RDF.IdentityCases.strict_offsets,
      ``RDF.DerivedCases.two_limits, ``RDF.DerivedCases.charge_limits,
      ``RDF.DerivedCases.across_assets, ``RDF.DerivedCases.dependent_chain,
      ``RDF.Rules.ground_refinement] do
    unless (env.find? thm).any (·.isTheorem) do throwError "Missing reference theorem {thm}"
    for ax in ← collectAxioms thm do
      unless ax ∈ [``propext, ``Classical.choice, ``Quot.sound] do
        throwError "Unexpected axiom {ax} in {thm}"
