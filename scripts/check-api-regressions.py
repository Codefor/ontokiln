"""Replay Rust entry-point and Dataset controls against named native tests."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

import spec_matrix

CHAIN = "v4_api_composition", "custom_chain_views_overlay_and_validation_survive_delivery"
NAMES = "v4_api_composition", "duplicate_documents_and_inferred_graph_catalog_survive_reload"
LOADER = "v4_artifact_contract", "ordinary_loader_checks_semantics_and_completion_independently"
VIEWS = "v4_api_composition", "public_views_match_reachability_before_and_after_reload"
PATH_CASE = "v4_shacl", "compact_property_path_never_becomes_a_wildcard"
ADAPTER = "ontokiln-reasoner", "v4::tests::dataset_bound_rows_match_direct_filtering"
NAMED_STOP = "ontokiln-reasoner", "v4::controlled::tests::rejected_named_rows_poll_the_request_scope"
PULL = "ontokiln-reasoner", "v4::tests::lazy_streams_stop_at_each_visible_row"
UNION_WINDOW = "ontokiln-pack", "v4::tests::checked_union_keeps_its_key_and_can_stop_inside_hidden_rows"
NATIVE_CACHE = "ontokiln", "engine::tests::full_shacl_core_runs_on_memory_pack"
NATIVE_PUBLICATION = "ontokiln", "shacl::native_cache_tests::cancelled_build_can_be_retried_in_the_same_cache"
NATIVE_WAIT = "ontokiln", "shacl::native_cache_tests::waiting_for_native_graph_obeys_the_readers_deadline"
FOCUS_PLAN = "ontokiln", "rdf_graph::ordered_shape_tests::focus_plan_preserves_each_binding_and_rejects_cached_ask"
SCHEMA_LOCK = "ontokiln", "shacl::native_cache_tests::schema_compilation_only_blocks_the_same_slot"
EMBEDDED_STOP = "ontokiln", "engine::tests::embedded_graph_stop_leaves_the_unbuilt_cache_for_retry"
VALIDATION_GRAPH_CLOSURE = "ontokiln", "engine::tests::validation_graph_retains_inferred_facts"
PROJECTED_COMPONENTS = ("ontokiln", "shacl::native_cache_tests::projected_native_checks_between_components")
PROJECTION_STOP = "ontokiln", "shacl::native_cache_tests::value_projection_stops_in_the_second_window_and_before_return"
CORE_STOP = "ontokiln", "rdf_graph::ordered_shape_tests::core_pack_reads_poll_while_skipping_duplicate_quads"
REPORT_SORT = "ontokiln", "shacl::tests::report_rows_keep_compact_json_order_with_reused_keys"
REPORT_FOCUS_ORDER = "ontokiln", "shacl::tests::report_focus_preview_matches_the_full_json_order"
HEAD_BLOCK_CHARGE = "ontokiln-compiler", "v4_materialize::governed::tests::block_build_charge_covers_reverse_order"
HEAD_BUCKET_CEIL = "ontokiln-compiler", "v4_materialize::governed::tests::bucket_segments_include_both_endpoints"
REPORT_WIRE_BOUND = "ontokiln", "shacl::wire::tests::compact_rows_bound_worst_case_escaping"
REPORT_WIRE_ORDER = "ontokiln", "shacl::wire::tests::compact_and_retained_rows_share_value_order_and_deduplication"
REPORT_CHECKPOINTS = "ontokiln", "shacl::report::tests::report_stops_before_sort_and_after_sort"
NATIVE_REPORT_STOP = "ontokiln", "shacl::native_cache_tests::native_report_stops_inside_lexical_scan_and_alias_expansion"
SMALL_NATIVE_REPORT = "ontokiln", "shacl::native_cache_tests::native_report_coalesces_small_passes_but_checks_both_boundaries"
ORIGINAL_VALUE_REPORT = "ontokiln", "shacl::native_cache_tests::original_value_reports_poll_across_components_and_before_return"
LANGUAGE_STOP = "ontokiln", "shacl::native_cache_tests::language_ranges_poll_by_width_and_before_return"
LANGUAGE_MATCH = "ontokiln", "shacl::native_cache_tests::language_ranges_keep_wildcard_prefix_and_rdf_value_semantics"
DEFERRED = "ontokiln", "engine::tests::external_pack_validation_defers_graph_until_sparql"
OVERLAY = {"overlay-skip", "overlay-match", "overlay-overlap", "overlay-external-identity",
           "overlay-build-object", "dataset-overlay-only"}
PROJECTION = "ontokiln-compiler", "v4::tests::subject_type_filters_use_late_types_and_keep_scoped_blank_nodes"
PREPARE_WINDOW = "ontokiln-compiler", "v4::tests::checked_parser_stops_before_a_late_syntax_error"
NORMALIZE_WINDOW = "ontokiln-compiler", "v4::tests::checked_normalization_stops_before_remapping_the_next_window"
COMPACT_WINDOW = "ontokiln-pack", "v4::tests::checked_compaction_discards_the_prefix_before_validating_the_next_window"
EMBEDDED_SHAPE_WINDOW = "ontokiln", "shacl::shapes::tests::embedded_shape_reads_poll_while_skipping_physical_duplicates"
EMBEDDED_NATIVE = "ontokiln", "engine::tests::embedded_class_builds_the_native_union_without_a_string_graph"
PACK_NATIVE_STOP = "ontokiln", "shacl::native_cache_tests::packed_native_build_stops_inside_duplicates_and_before_handoff"
CLASS_PROJECTION = "ontokiln", "engine::tests::embedded_class_projection_matches_full_graph_with_and_without_inference"
CLASS_WINDOW = "ontokiln", "shacl::native_cache_tests::class_projection_counts_physical_rows_and_checks_duplicate_windows"
VISIT_BUDGET = "ontokiln", "shacl::tests::repeated_property_child_preserves_the_exact_visit_budget"
EXPECTED = {
    "cost-prepare": PREPARE_WINDOW,
    "cost-normalizebudget": NORMALIZE_WINDOW,
    "cost-compactbudget": COMPACT_WINDOW,
    "api-validate-native-publication": NATIVE_PUBLICATION,
    "api-validate-native-wait": NATIVE_WAIT,
    "api-validate-focus-kind": FOCUS_PLAN,
    "api-validate-schema-directory-lock": SCHEMA_LOCK,
    "api-validate-prepared-path-shape": ("v4_shacl", "prepared_paths_are_scoped_to_shape_and_validation"),
    "api-validate-embedded-window": EMBEDDED_STOP,
    "api-validate-embedded-before-set": EMBEDDED_STOP,
    "api-validate-embedded-admission-view": (
        "v4_shacl", "embedded_admission_checks_predicates_in_the_full_pack_closure"
    ),
    "api-validate-embedded-admission-tail": (
        "v4_shacl", "embedded_admission_checks_terms_beyond_the_index_probe_limit"
    ),
    "api-validate-shape-row-head": (
        "v4_shacl", "reachable_schema_projection_keeps_the_first_constraint_in_both_walks"
    ),
    "api-validate-embedded-shape-closure": (
        "v4_shacl", "embedded_shape_lookup_uses_inferred_and_named_constraints"
    ),
    "api-validate-embedded-shape-window": EMBEDDED_SHAPE_WINDOW,
    "api-validate-embedded-shape-cache-bound": EMBEDDED_SHAPE_WINDOW,
    "api-validate-core-stop": CORE_STOP,
    "decision-09cache": ("v4_shacl", "logical_lists_propagate_late_errors_and_keep_repeated_members"),
    "decision-09cache-key": VISIT_BUDGET,
    "decision-09cache-report": ("v4_shacl", "native_values_preserve_lexical_identity_and_parent_visits"),
    "decision-09report": ("v4_shacl", "direct_select_preserves_each_solution_before_deduplication"),
    "decision-09sort": REPORT_SORT,
    "decision-09focus": REPORT_FOCUS_ORDER,
    "cost-shacl-list-room": ("v4_shacl", "logical_list_keeps_the_exact_input_limit"),
    "cost-shacl-wire-size": REPORT_WIRE_BOUND,
    "cost-shacl-wire-order": REPORT_WIRE_ORDER,
    "cost-headblock-rank": ("v4_governed", "unordered_rule_heads_dedup_indexed_blocks_and_keep_the_tight_scan"),
    "cost-headblock-work": HEAD_BLOCK_CHARGE,
    "cost-headbitmap-address": ("v4_governed", "multi_bucket_rule_heads_preserve_rows_at_bitmap_migration"),
    "cost-headbitmap-charge": ("v4_governed", "multi_bucket_rule_heads_preserve_rows_at_bitmap_migration"),
    "cost-headbucket-ceil": HEAD_BUCKET_CEIL,
    "report-before-sort": REPORT_CHECKPOINTS,
    "report-after-sort": REPORT_CHECKPOINTS,
    "cost-outputedge": ("v4_shacl", "controlled_report_bytes_are_exact_and_never_publish_a_prefix"),
    "api-dataset-named-unchecked": NAMED_STOP,
    "api-validate-sparql-unmetered": (
        "v4_shacl", "controlled_validation_discards_stops_and_preserves_completed_violations"),
    "cost-unionwindow": UNION_WINDOW,
    **{"cost-" + name: ("v4_governed", "filter_scope_and_truth")
       for name in ("both", "either", "ops")},
    **{"cost-" + name: ("v4_governed", "skew_sampling")
       for name in ("position", "mean", "raise", "scale")},
    **{"cost-" + name: ("v4_governed", "optional_preserves_left_bags")
       for name in ("outer", "floor")},
    **{"cost-" + name: ("v4_governed", "distinct_chooses_bounded_storage")
       for name in ("bitmap", "entry", "bits", "absent")},
    **{"cost-" + name: ("v4_governed", "projection_blocks")
       for name in ("blocksize", "stable", "copies", "decode", "attempt")},
    "cost-reclaim": ("v4_governed", "recover_output_space"),
    "cost-water": ("v4_governed", "recover_output_space"),
    "cost-batch": ("v4_governed", "skew_sampling"),
    "cost-penalty": ("v4_governed", "partial_hash_tables"),
    "cost-freed": ("v4_governed", "partial_hash_tables"),
    "cost-turns": ("v4_governed", "rules_reach_verified_closure_or_publish_nothing"),
    **{"cost-" + name: ("v4_governed", "price_and_choose")
       for name in ("price", "repeat", "words", "room", "seek", "choice")},
    "cost-bucket": ("v4_controlled", "streaming_hash_bucket_keeps_multiplicity_order_and_optional_fallback"),
    "cost-resume": ("v4_controlled", "streaming_hash_bucket_keeps_multiplicity_order_and_optional_fallback"),
    "cost-fallback": ("v4_controlled", "streaming_hash_bucket_keeps_multiplicity_order_and_optional_fallback"),
    "cost-runtime-ceiling": ("v4_controlled", "group_concat_byte_limit_counts_live_utf8_and_separators"),
    "cost-meter": ("v4_controlled", "buffered_rows_are_live_across_nested_operators_and_released_on_early_drop"),
    "decision-01list": ("v4_build_compatibility", "property_chain_lists_across_documents_retain_full_recursive_closure"),
    "decision-03pair": PROJECTION,
    "decision-11stop": ("v4_controlled", "inner_scans_cannot_publish_partial_aggregates_or_false_negatives"),
    "decision-12fp": ("v4_explain", "field_lineage_on_reloaded_pack_is_grounded_and_recipe_bound"),
    "decision-13axis": ("v4_analysis", "multivalued_inputs_exact_branches_and_local_witnesses"),
    "decision-16side": ("v4_analysis", "differences_bind_recipes_and_preserve_transitions"),
    "decision-16flip": ("v4_analysis", "differences_bind_recipes_and_preserve_transitions"),
    "decision-01": ("v4_build_compatibility", "public_build_and_compile_materialize_paths_keep_the_same_complete_pack"),
    "decision-02": ("v4_build_compatibility", "invalid_sources_keep_first_source_error_and_existing_rule_admission"),
    "decision-03": PROJECTION,
    "decision-04": ("v4_artifact_contract", "inspect_reports_the_digest_and_raw_pack_from_one_image"),
    "decision-05": ("v4_artifact_contract", "malformed_or_incompatible_public_fields_are_rejected"),
    "decision-06": ("v4_bindings", "local_query_distinguishes_prefixed_names_from_remote_operators"),
    "decision-07": ("v4_bindings", "supplied_values_are_rdf_data_even_when_they_look_like_template_slots"),
    "decision-08": ("v4_analysis", "scenario_rejects_reserved_writes_before_deduplication"),
    "decision-09": ("v4_shacl", "selected_property_keeps_native_sibling_constraints"),
    "decision-10focus": ("v4_shacl", "traced_closed_shapes_use_the_value_subject_and_paths_do_not_fake_edges"),
    "decision-10tag": ("v4_shacl", "traced_reports_keep_definition_scopes_and_exact_physical_sources"),
    "decision-10": ("v4_shacl", "traced_reports_keep_definition_scopes_and_exact_physical_sources"),
    "decision-11": ("v4_controlled", "inner_scans_cannot_publish_partial_aggregates_or_false_negatives"),
    "decision-12": ("v4_explain", "replay_rejects_a_valid_but_unused_assertion"),
    "decision-13": ("v4_analysis", "multivalued_inputs_exact_branches_and_local_witnesses"),
    "decision-14": ("v4_incremental", "error_paths_and_relative_iris_do_not_trust_an_apparent_hit"),
    "decision-16": ("v4_analysis", "differences_bind_recipes_and_preserve_transitions"),
    **{f"rebuild-{name}": ("v4_incremental", "full_verification_compares_every_field_and_the_last_source")
       for name in ("metadata", "dictionary", "count", "quad", "bit", "sources", "tail")},
    "rebuild-ignore-error": ("v4_incremental", "failed_full_verification_never_saves_the_candidate"),
    **{f"api-validate-composed-{name}": (
        "v4_shacl", "composed_parent_reuses_full_property_report_and_rejects_late_cycles")
       for name in ("focus", "forward", "cache")},
    **{f"api-validate-nested-{name}": ("v4_shacl", "nested_property_reports_keep_each_failing_value")
       for name in ("term", "node", "not", "group")},
    **{name: ("v4_shacl", "named_logical_members_keep_native_constraints_after_reload")
       for name in ("api-validate-logic-names", "api-validate-logic-values",
                    "api-validate-compiled-shape-label")},
    "api-validate-projected-native-component": (
        "v4_shacl", "count_only_projection_matches_the_full_native_graph_at_every_focus"
    ),
    "api-validate-projected-value-object": (
        "v4_shacl", "count_only_projection_matches_the_full_native_graph_at_every_focus"
    ),
    "api-validate-projected-value-subject": (
        "v4_shacl", "direct_projection_preserves_empty_and_invalid_foci_and_overlapping_class_paths"
    ),
    "api-validate-native-literal-spellings": (
        "v4_shacl", "native_values_preserve_lexical_identity_and_parent_visits"
    ),
    "api-validate-native-report-lexical-window": NATIVE_REPORT_STOP,
    "api-validate-native-report-emit-window": NATIVE_REPORT_STOP,
    "api-validate-native-report-short-values": SMALL_NATIVE_REPORT,
    "api-validate-native-report-short-entry": SMALL_NATIVE_REPORT,
    "api-validate-original-value-window": ORIGINAL_VALUE_REPORT,
    "api-validate-original-value-finish": ORIGINAL_VALUE_REPORT,
    "api-validate-original-value-display": ORIGINAL_VALUE_REPORT,
    "api-validate-language-window": LANGUAGE_STOP,
    "api-validate-language-finish": LANGUAGE_STOP,
    "api-validate-language-prefix": LANGUAGE_MATCH,
    **{name: ("v4_governed", "bounded_subject_overlap_quotes_the_full_correlated_slice")
       for name in ("cost-overlap-budget", "cost-overlap-equal", "cost-hash-entry", "cost-hash-probe-quote")},
    **{name: ("v4_shacl", "logical_lists_propagate_late_errors_and_keep_repeated_members")
       for name in ("api-validate-logic-xone", "constraint-logic-early", "constraint-logic-invert")},
    **{name: ("v4_shacl", "visits_reuse_completed_pairs_only_within_one_validation")
       for name in ("api-validate-visit-key", "api-validate-visit-depth",
                    "constraint-visit-save", "constraint-visit-cycle")},
    "api-validate-distinct-visit-child": VISIT_BUDGET,
    **{name: ("v4_shacl", "composed_reports_keep_focus_and_custom_value_identity")
       for name in ("api-validate-focus-term", "api-validate-value-term")},
    "api-dataset-select-blank": ("v4_api_composition", "mixed_select_keeps_blank_links_and_rejects_bad_rows_atomically"),
    "api-derived-output-slot": ("v4_bindings", "bound_projection_keeps_unbound_positions_and_duplicate_rows"),
    "cost-public-slot": ("v4_bindings", "bound_projection_keeps_unbound_positions_and_duplicate_rows"),
    "cost-class-width": (
        "v4_shacl", "embedded_class_projection_charges_type_and_subclass_candidates_before_reading"
    ),
    "api-derived-late-prefix": ("v4_api_composition", "fresh_links_keep_all_32_scopes_and_prior_bindings"),
    **{name: ("v4_api_composition", "construct_blank_identity_is_per_occurrence_and_per_query")
       for name in ("api-dataset-blank-collapse", "api-dataset-blank-split")},
    **{name: ("v4_api_composition", "derived_chain_reads_all_prior_facts_and_discards_failures")
       for name in ("api-derived-visible", "api-derived-extend", "isolation-query-order",
                    "isolation-query-visibility", "isolation-query-replace", "isolation-query-partial")},
    **{name: ("v4_api_composition", "derived_limits_span_assets_and_stop_at_the_first_error")
       for name in ("api-derived-carry", "api-derived-full-set", "api-derived-error",
                    "api-derived-count", "charge-increment", "charge-fact-limit",
                    "charge-duplicate", "charge-priority")},
    **{f"api-dataset-{name}": ("v4_api_composition", "derived_columns_are_named_and_each_visit_counts_across_reload")
       for name in ("select-columns", "select-direction", "select-failure",
                    "construct-direction", "construct-failure")},
    "api-dataset-copy": ADAPTER,
    **{name: PULL for name in ("pull-named-advance", "pull-added-filter", "pull-base-advance",
                               "pull-prefetch", "pull-restart", "pull-drop-tail")},
    "api-dataset-added": ADAPTER,
    "api-dataset-default-output": ADAPTER,
    **{name: ADAPTER for name in sorted(OVERLAY | {"api-dataset-overlay-keys"})},
    **{name: ADAPTER for name in ("api-dataset-ignore-graph", "dataset-bound-foreign",
                                 "dataset-bound-stored", "dataset-graph", "dataset-dispatch", "dataset-project")},
    **{f"api-dataset-{name}": ("v4_api_composition", "mixed_graph_answers_preserve_view_scope_and_multiplicity")
       for name in ("named-view", "named-keys", "named-graph", "named-output", "register-bit", "union-keys")},
    "union-omit-object": ("v4_rdf_reference", "rdf_views_match_lean_before_and_after_delivery"),
    "eval-scope": ("v4_shacl", "direct_select_binds_the_current_shape_on_each_evaluation"),
    "eval-solution-row": ("v4_shacl", "direct_select_preserves_each_solution_before_deduplication"),
    "eval-solution-failure": ("v4_shacl", "direct_select_failure_is_not_an_ordinary_violation"),
    "query-iri-whitespace": PATH_CASE,
    "query-comment-cr": PATH_CASE,
    "api-query-bound-view": VIEWS,
    "api-query-bound-input": VIEWS,
    "api-derived-standalone": VIEWS,
    "api-validate-nullable": ("v4_shacl", "explicit_focus_can_take_zero_steps_outside_the_graph"),
    "api-validate-inactive-custom-shape": ("v4_shacl", "inactive_custom_constraints_are_scoped_to_the_shape"),
    "api-validate-nullable-cache": ("v4_shacl", "explicit_focus_can_take_zero_steps_outside_the_graph"),
    "api-validate-inverse": ("v4_shacl", "native_inverse_sequences_reverse_every_step"),
    "constraint-sibling-stop": ("v4_shacl", "qualified_sibling_failure_survives_an_earlier_match"),
    "api-validate-qualified-prefix": ("v4_shacl", "qualified_count_propagates_failure_after_a_valid_value"),
    "api-validate-qualified-limit": ("v4_shacl", "qualified_bounds_report_each_property_violation_once"),
    "api-validate-qualified-row": ("v4_shacl", "qualified_bounds_report_each_property_violation_once"),
    "api-validate-qualified-parents": ("v4_shacl", "qualified_siblings_from_all_parents_can_abort_a_later_target"),
    "api-validate-qualified-order": ("v4_shacl", "qualified_sibling_order_selects_the_first_error"),
    "api-validate-sibling-child": ("v4_shacl", "qualified_sibling_failure_survives_an_earlier_match"),
    "api-validate-sibling-scope": ("v4_shacl", "selected_property_keeps_native_sibling_constraints"),
    "api-validate-sibling": ("v4_shacl", "disjoint_siblings_exclude_the_current_value_shape_across_properties"),
    "api-validate-native-cache": NATIVE_CACHE,
    "api-validate-native-embedded": EMBEDDED_NATIVE,
    "api-validate-native-pack-window": PACK_NATIVE_STOP,
    "api-validate-native-pack-finish": PACK_NATIVE_STOP,
    "api-validate-class-view": CLASS_PROJECTION,
    "api-validate-class-subclass": CLASS_PROJECTION,
    "api-validate-class-window": CLASS_WINDOW,
    "api-validate-class-budget": CLASS_WINDOW,
    "api-validate-projection-class": (
        "v4_shacl", "mixed_value_projection_matches_native_union_and_keeps_graph_dependencies"),
    "api-validate-projection-kind": NATIVE_CACHE,
    "api-validate-projection-embedded": (
        "v4_shacl", "embedded_projection_matches_the_full_union_across_foci"),
    "api-validate-projection-window": PROJECTION_STOP,
    "api-validate-projection-components": PROJECTED_COMPONENTS,
    "api-validate-projection-finish": PROJECTION_STOP,
    "api-validate-count-projection": (
        "v4_shacl", "direct_projection_preserves_empty_and_invalid_foci_and_overlapping_class_paths"),
    **{f"api-validate-native-{name}": ("v4_shacl", "native_shapes_read_distinct_pack_closure_before_and_after_reload")
       for name in ("view", "columns")},
    "api-validate-eager": DEFERRED,
    "api-validate-empty-dataset": DEFERRED,
    **{f"api-validate-sparql-{name}": (
        "v4_shacl", "shacl_sparql_uses_deduplicated_closure_without_named_graphs")
       for name in ("view", "graphs")},
    "api-validate-external": ("v4_shacl", "shacl_sparql_constraint_and_sequence_path_consume_closure"),
    **{f"api-prepare-{name}": ("v4_api_composition", "empty_document_keeps_its_slot_across_preparation_and_rule_remapping")
       for name in ("documents", "repeat", "pairing", "local-id")},
    "api-validate-view": VALIDATION_GRAPH_CLOSURE,
    **{f"api-{name}": CHAIN for name in (
        "prepare-digest", "prepare-rules", "materialize-user", "materialize-output",
        "save-index", "query-local", "query-view", "dataset-bindings", "derived-overlay",
        "derived-budget", "validate-focus", "validate-count",
    )},
    **{f"api-materialize-{name}": ("v4_rdf_reference", "kernel::new_constants_keep_slots_and_graphs_after_delivery")
       for name in ("remap", "filter")},
    **{f"api-materialize-{name}": ("v4_api_composition", "physical_rows_keep_their_own_assertion_and_sources")
       for name in ("bitmap", "range", "origins")},
    **{name: ("v4_api_composition", "grouped_sources_stay_with_their_rows_when_constants_interleave")
       for name in ("api-materialize-groups", "ids-expand-order", "ids-expand-index", "ids-interval-end")},
    **{name: ("v4_api_composition", "inactive_body_and_head_constants_are_in_the_delivered_dictionary")
       for name in ("api-materialize-head", "api-materialize-body", "rule-constants-column")},
    **{name: ("v4_api_composition", "equal_keys_across_parallel_partitions_keep_flags_and_sources")
       for name in ("compact-key", "pack-assemble", "pack-borrow", "api-save-columns")},
    **{f"api-{name}": ("v4_api_composition", "pack_ids_resolve_to_exact_words_and_document_names")
       for name in ("load-spelling", "materialize-documents", "load-documents", "save-width", "load-term-id")},
    **{f"api-materialize-{name}": ("v4_api_composition", "sparse_rule_seeds_keep_head_novelty_graphs_and_inactive_sources")
       for name in ("seed-head", "seed-variable", "source-position")},
    "api-materialize-checked-rows": (
        "v4_api_composition", "sorted_compaction_rejects_malformed_rows_before_they_can_merge"),
    "api-load-provenance": NAMES,
    "api-dataset-names": NAMES,
    "api-load-validate": LOADER,
    "api-load-flag": LOADER,
}


def run(root, env, case, expected):
    suite, name = case
    target = ["-p", suite, "--lib"] if case in (
        ADAPTER, PULL, DEFERRED, NATIVE_CACHE, NATIVE_PUBLICATION, NATIVE_WAIT, FOCUS_PLAN, SCHEMA_LOCK, EMBEDDED_STOP,
        VALIDATION_GRAPH_CLOSURE, PROJECTION, PROJECTION_STOP, PROJECTED_COMPONENTS,
        UNION_WINDOW, NAMED_STOP, CORE_STOP, REPORT_SORT, REPORT_FOCUS_ORDER, REPORT_WIRE_BOUND, REPORT_WIRE_ORDER, REPORT_CHECKPOINTS,
        PREPARE_WINDOW, NORMALIZE_WINDOW, COMPACT_WINDOW, HEAD_BLOCK_CHARGE, HEAD_BUCKET_CEIL,
        EMBEDDED_SHAPE_WINDOW, EMBEDDED_NATIVE, PACK_NATIVE_STOP, CLASS_PROJECTION, CLASS_WINDOW, VISIT_BUDGET,
        NATIVE_REPORT_STOP, SMALL_NATIVE_REPORT, ORIGINAL_VALUE_REPORT, LANGUAGE_STOP, LANGUAGE_MATCH,
    ) else ["--test", suite]
    result = subprocess.run(
        ["cargo", "test", "--locked", *target, "--", "--exact", name],
        cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    code, status = (0, "ok") if expected else (101, "FAILED")
    # A broken build, a filtered-out test, or a different failure cannot pass.
    if result.returncode != code or f"test {name} ... {status}" not in result.stdout.splitlines():
        raise RuntimeError(f"Expected {name} ... {status}\n{result.stdout}")


def main():
    os.chdir(Path(__file__).resolve().parents[1])
    controls = spec_matrix.validate_rust(Path(spec_matrix.RUST_CONTROLS).read_text())
    prefixes = (
        "decision-", "rebuild-", "pull-", "dataset-bound-", "rule-constants-", "compact-key", "pack-assemble", "pack-borrow",
        "api-", "charge-", "isolation-query-", "ids-expand-", "ids-interval-", "query-iri-", "query-comment-", "eval-solution-",
        "eval-scope", "union-", "constraint-logic-", "constraint-sibling-", "constraint-visit-save", "constraint-visit-cycle",
    )
    entries = {k for k in controls if k.startswith(prefixes) or k in OVERLAY or k in
               ("cost-prepare", "cost-normalizebudget", "cost-compactbudget", "cost-runtime-ceiling", "cost-meter", "cost-bucket", "cost-resume", "cost-fallback", "cost-unionwindow", "cost-outputedge",
                "cost-shacl-wire-order", "cost-shacl-wire-size", "cost-shacl-list-room", "cost-class-width", "cost-public-slot",
                "cost-headblock-rank", "cost-headblock-work",
                "cost-headbitmap-address", "cost-headbitmap-charge", "cost-headbucket-ceil",
                "cost-both", "cost-either", "cost-ops", "cost-position", "cost-mean", "cost-raise", "cost-scale",
                "cost-overlap-budget", "cost-overlap-equal", "cost-hash-entry", "cost-hash-probe-quote",
                "cost-batch", "cost-penalty", "cost-freed", "cost-reclaim", "cost-water",
                "cost-blocksize", "cost-stable", "cost-copies", "cost-decode", "cost-attempt",
                "cost-outer", "cost-floor", "cost-bitmap", "cost-entry", "cost-bits", "cost-absent",
                "cost-turns", "cost-price", "cost-repeat", "cost-words", "cost-room", "cost-seek", "cost-choice",
                "dataset-graph", "dataset-dispatch", "dataset-project",
                "report-before-sort", "report-after-sort")}
    if entries != EXPECTED.keys():
        raise ValueError(f"Review API controls {entries ^ EXPECTED.keys()}")
    # Keep the checkout intact even on interruption. Use the same revision
    # as the parent checkout for the build script in the isolated copy.
    revision = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    with TemporaryDirectory() as tmp:
        root = Path(tmp)
        # Sharing a target directory across checkouts can let ordinary
        # tests link a mutant library whose source path has the same name.
        env = dict(os.environ, ONTOKILN_BUILD_REVISION=revision,
                   CARGO_TARGET_DIR=str(root / "target"))
        for path in subprocess.check_output(["git", "ls-files", "-z"], text=True).split("\0"):
            if path:
                (root / path).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(path, root / path)
        for case in sorted(set(EXPECTED.values())):
            run(root, env, case, True)
        for kind, case in EXPECTED.items():
            filename, old, new = controls[kind]
            path = root / filename
            original = path.read_text()
            try:
                path.write_text(original.replace(old, new))
                run(root, env, case, False)
                print(f"Native rejection of {kind} by {case[1]}", flush=True)
            finally:
                path.write_text(original)
        for case in sorted(set(EXPECTED.values())):
            run(root, env, case, True)
    print(f"Restored API tests passed after {len(entries)} Rust controls.")


if __name__ == "__main__":
    main()
