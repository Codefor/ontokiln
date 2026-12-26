#!/usr/bin/env bash
# Re-extract production Rust and check its neighboring Lean specification.
# Exit 41 denotes a rejected proof after successful generation and elaboration.
set -euo pipefail

kind=${1:?Use compiler, blank-scope, frozen-input, dictionary, wire, dataset, pulls, manifest, query, or shacl}
symbols=()
case "$kind" in
  compiler)
    pkg=ontokiln-compiler
    symbol=ontokiln_compiler::v4::term_remap::remap_quad
    symbols+=(--start-from ontokiln_compiler::v4::source_ids::allocate)
    symbols+=(--start-from ontokiln_compiler::v4::source_ids::flatten)
    symbols+=(--start-from ontokiln_compiler::v4::source_ids::interval)
    symbols+=(--start-from ontokiln_compiler::v4::source_ids::intern)
    symbols+=(--start-from ontokiln_compiler::v4_materialize::expand_terms)
    module=CompilerRust
    model=crates/compiler/src/v4/term_remap
    proof=crates/compiler/src/v4/TermRemapProof
    ;;
  blank-scope)
    pkg=ontokiln-compiler
    symbol=ontokiln_compiler::v4::blank_scope::label
    symbols+=(--start-from ontokiln_compiler::v4::blank_scope::source_number)
    module=BlankScopeRust
    model=crates/compiler/src/v4/blank_scope/Spec
    proof=crates/compiler/src/v4/blank_scope/Proof
    ;;
  frozen-input)
    pkg=ontokiln-compiler
    symbol=ontokiln_compiler::v4::frozen_input::verify
    symbols+=(--start-from ontokiln_compiler::v4::frozen_input::verify_observed)
    module=FrozenInputRust
    model=crates/compiler/src/v4/frozen_input/Spec
    proof=crates/compiler/src/v4/frozen_input/Proof
    ;;
  dictionary)
    pkg=ontokiln-pack
    symbol=ontokiln_pack::v4::dictionary::canonical_spelling
    module=DictionaryRust
    model=crates/pack/src/v4/dictionary/Spec
    proof=crates/pack/src/v4/dictionary/Proof
    ;;
  wire)
    pkg=ontokiln-pack
    symbol=ontokiln_pack::v4::wire_layout::matches_body_size
    symbols+=(--start-from ontokiln_pack::v4::wire_layout::section_end)
    symbols+=(--start-from ontokiln_pack::v4::compile_rows::statement_key)
    symbols+=(--start-from ontokiln_pack::v4::compile_rows::compact)
    symbols+=(--start-from ontokiln_pack::v4::frame::verify)
    symbols+=(--start-from ontokiln_pack::v4::frame::publish)
    symbols+=(--start-from ontokiln_pack::v4::body::encode)
    symbols+=(--start-from ontokiln_pack::v4::body::decode)
    module=PackWireRust
    model=crates/pack/src/v4/wire_layout/Spec
    proof=crates/pack/src/v4/wire_layout/Proof
    ;;
  pulls)
    # Isolated negative tests need only the pull loops from DatasetRust.
    pkg=ontokiln-reasoner
    symbol=ontokiln_reasoner::v4::delivery::bound
    for entry in project next_named next_added next_union; do
      symbols+=(--start-from "ontokiln_reasoner::v4::delivery::$entry")
    done
    module=DatasetRust
    model=crates/pack/src/v4/Iteration
    proof=crates/reasoner/src/v4/PullProof
    ;;
  dataset)
    pkg=ontokiln-reasoner
    symbol=ontokiln_reasoner::v4::dataset_route::route
    symbols+=(--start-from ontokiln_reasoner::v4::delivery)
    for entry in build externalize matches base; do
      symbols+=(--start-from "ontokiln_reasoner::v4::overlay::$entry")
    done
    for entry in accepts literal_valid consumed table_valid fill; do
      symbols+=(--start-from "ontokiln_reasoner::parameters::policy::$entry")
    done
    module=DatasetRust
    model=crates/reasoner/src/v4/dataset_route
    proof=crates/reasoner/src/v4/DatasetRouteProof
    ;;
  manifest)
    pkg=ontokiln
    symbol=ontokiln::artifact::binding::observe
    symbols+=(--start-from ontokiln::artifact::binding::bind)
    symbols+=(--start-from ontokiln::engine::publication::built)
    symbols+=(--start-from ontokiln::engine::charge_derived)
    for entry in fetch derive validation; do
      symbols+=(--start-from "ontokiln::engine::isolation::$entry")
    done
    module=ManifestRust
    model=src/artifact/binding
    proof=src/artifact/BindingProof
    ;;
  query)
    pkg=ontokiln
    symbol=ontokiln::query::request::accepted
    symbols+=(--start-from ontokiln::query::request::local_tokens)
    symbols+=(--start-from ontokiln::query::request::iri_end)
    symbols+=(--start-from ontokiln::query::request::comment_end)
    symbols+=(--start-from ontokiln::query::request::project)
    symbols+=(--start-from ontokiln::query::request::run)
    symbols+=(--start-from ontokiln::query::request::derived_columns)
    module=QueryRust
    model=src/query/request
    proof=src/query/RequestProof
    ;;
  shacl)
    pkg=ontokiln
    symbol=ontokiln::shacl::budget::admit
    symbols+=(--start-from ontokiln::shacl::budget::evaluate)
    symbols+=(--start-from ontokiln::shacl::report::aggregate)
    symbols+=(--start-from ontokiln::shacl::report::aggregate_checked)
    symbols+=(--start-from ontokiln::shacl::targets::discover)
    symbols+=(--start-from ontokiln::shacl::targets::choose)
    symbols+=(--start-from ontokiln::shacl::targets::data_view)
    symbols+=(--start-from ontokiln::shacl::path::render)
    for entry in failed outside declaration violation tally qualifies combine; do
      symbols+=(--start-from "ontokiln::shacl::constraints::$entry")
    done
    for entry in native scope direct check product solutions; do
      symbols+=(--start-from "ontokiln::shacl::evaluation::$entry")
    done
    module=ShaclRust
    model=src/shacl/budget
    proof=src/shacl/BudgetProof
    ;;
  *)
    echo "Unknown proof: $kind" >&2
    exit 2
    ;;
esac

repo=$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
: "${PACK_AENEAS_DIR:?Path to the pinned Aeneas release directory}"
: "${PACK_AENEAS_LIB:?Path to the pinned Aeneas Lean release lib/lean directory}"
: "${PACK_LEAN_BIN:?Path to Lean 4.36.0 bin directory}"
out=${CORE_PROOF_OUT:-"$repo/target/source-$kind"}
mkdir -p "$out/$(dirname "$model")" "$out/$(dirname "$proof")"
out=$(cd "$out" && pwd)
export PATH="$PACK_LEAN_BIN:$PATH"

nightly=nightly-2026-11-25
sysroot=$(rustc "+$nightly" --print sysroot)
cd "$repo"
RUSTUP_TOOLCHAIN="$nightly" LD_LIBRARY_PATH="$sysroot/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
  CARGO_TARGET_DIR="${PACK_CAPTURE_TARGET:-$out/cargo}" \
  "$PACK_AENEAS_DIR/charon" cargo --preset=aeneas --sysroot default \
  --start-from "$symbol" "${symbols[@]}" --dest-file "$out/$module.llbc" -- -p "$pkg" --lib --locked
"$PACK_AENEAS_DIR/aeneas" -backend lean -loops-to-rec -dest "$out" "$out/$module.llbc"

lake_paths=$(cd "${PACK_AENEAS_PROJECT:-$PACK_AENEAS_DIR/backends/lean}" && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$PACK_AENEAS_LIB:$lake_paths"
(cd "$out" && lean -o "$module.olean" "$module.lean")
lean -DwarningAsError=true -o "$out/$model.olean" "$model.lean"
lean -DwarningAsError=true -o "$out/$proof.olean" "$proof.lean" || exit 41
if [[ "$kind" == dataset ]]; then
  lean -DwarningAsError=true -o "$out/crates/reasoner/src/v4/OverlayProof.olean" crates/reasoner/src/v4/OverlayProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/crates/reasoner/src/v4/DeliveryProof.olean" crates/reasoner/src/v4/DeliveryProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/crates/reasoner/src/v4/ScanRequest.olean" crates/reasoner/src/v4/ScanRequest.lean
  lean -DwarningAsError=true -o "$out/crates/reasoner/src/v4/DispatchProof.olean" crates/reasoner/src/v4/DispatchProof.lean || exit 41
  mkdir -p "$out/crates/reasoner/src/parameters"
  model=crates/reasoner/src/parameters/policy
  lean -DwarningAsError=true -o "$out/$model.olean" "$model.lean"
  lean -DwarningAsError=true -o "$out/crates/reasoner/src/parameters/PolicyProof.olean" crates/reasoner/src/parameters/PolicyProof.lean || exit 41
fi
if [[ "$kind" == shacl ]]; then
  lean -DwarningAsError=true -o "$out/src/shacl/VisitProof.olean" src/shacl/VisitProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/report.olean" src/shacl/report.lean
  lean -DwarningAsError=true -o "$out/src/shacl/ReportProof.olean" src/shacl/ReportProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/targets.olean" src/shacl/targets.lean
  lean -DwarningAsError=true -o "$out/src/shacl/TargetsProof.olean" src/shacl/TargetsProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/path.olean" src/shacl/path.lean
  lean -DwarningAsError=true -o "$out/src/shacl/PathProof.olean" src/shacl/PathProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/constraints.olean" src/shacl/constraints.lean
  for dep in crates/pack/src/v4/Rdf crates/compiler/src/v4_materialize/RdfRules \
      crates/reasoner/src/v4/Algebra src/shacl/RdfPath src/shacl/RdfValidation src/shacl/RdfNested; do
    mkdir -p "$out/$(dirname "$dep")"
    lean -DwarningAsError=true -o "$out/$dep.olean" "$dep.lean"
  done
  lean -DwarningAsError=true -o "$out/src/shacl/ConstraintsProof.olean" src/shacl/ConstraintsProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/LogicalProof.olean" src/shacl/LogicalProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/NestedProof.olean" src/shacl/NestedProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/EvaluationProof.olean" src/shacl/EvaluationProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/RdfBatch.olean" src/shacl/RdfBatch.lean
  lean -DwarningAsError=true -o "$out/src/shacl/ValueReportProof.olean" src/shacl/ValueReportProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/BatchProof.olean" src/shacl/BatchProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/VisitReportProof.olean" src/shacl/VisitReportProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/CachedDirectProof.olean" src/shacl/CachedDirectProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/shacl/RdfComposed.olean" src/shacl/RdfComposed.lean
  lean -DwarningAsError=true -o "$out/src/shacl/ComposedProof.olean" src/shacl/ComposedProof.lean || exit 41
fi
if [[ "$kind" == manifest ]]; then
  mkdir -p "$out/src/engine"
  lean -DwarningAsError=true -o "$out/src/engine/publication.olean" src/engine/publication.lean
  lean -DwarningAsError=true -o "$out/src/engine/PublicationProof.olean" src/engine/PublicationProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/src/engine/isolation.olean" src/engine/isolation.lean
  lean -DwarningAsError=true -o "$out/src/engine/IsolationProof.olean" src/engine/IsolationProof.lean || exit 41
  for model in crates/pack/src/v4/Rdf crates/reasoner/src/v4/{Algebra,Probes} src/query/Derived; do
    mkdir -p "$out/$(dirname "$model")"
    lean -DwarningAsError=true -o "$out/$model.olean" "$model.lean"
  done
  lean -DwarningAsError=true -o "$out/src/engine/ChargeProof.olean" src/engine/ChargeProof.lean || exit 41
fi
if [[ "$kind" == compiler ]]; then
  model=crates/compiler/src/v4/source_ids
  lean -DwarningAsError=true -o "$out/$model.olean" "$model.lean"
  lean -DwarningAsError=true -o "$out/crates/compiler/src/v4/SourceIdsProof.olean" crates/compiler/src/v4/SourceIdsProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/crates/compiler/src/v4/IntervalProof.olean" crates/compiler/src/v4/IntervalProof.lean || exit 41
  mkdir -p "$out/crates/compiler/src/v4_materialize"
  model=crates/compiler/src/v4_materialize/expansion
  lean -DwarningAsError=true -o "$out/$model.olean" "$model.lean"
  lean -DwarningAsError=true -o "$out/crates/compiler/src/v4_materialize/ExpansionProof.olean" crates/compiler/src/v4_materialize/ExpansionProof.lean || exit 41
fi
if [[ "$kind" == wire ]]; then
  model=crates/pack/src/v4/compile_rows
  lean -DwarningAsError=true -o "$out/$model.olean" "$model.lean"
  lean -DwarningAsError=true -o "$out/crates/pack/src/v4/CompileRowsProof.olean" crates/pack/src/v4/CompileRowsProof.lean || exit 41
  lean -DwarningAsError=true -o "$out/crates/pack/src/v4/transfer.olean" crates/pack/src/v4/transfer.lean
  lean -DwarningAsError=true -o "$out/crates/pack/src/v4/SortProof.olean" crates/pack/src/v4/SortProof.lean || exit 41
  model=crates/pack/src/v4/frame
  lean -DwarningAsError=true -o "$out/$model.olean" "$model.lean"
  lean -DwarningAsError=true -o "$out/crates/pack/src/v4/FrameProof.olean" crates/pack/src/v4/FrameProof.lean || exit 41
  model=crates/pack/src/v4/body
  lean -DwarningAsError=true -o "$out/$model.olean" "$model.lean"
  lean -DwarningAsError=true -o "$out/crates/pack/src/v4/BodyProof.olean" crates/pack/src/v4/BodyProof.lean || exit 41
fi
