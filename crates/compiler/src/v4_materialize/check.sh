#!/usr/bin/env bash
# Exit 41 means extraction and compilation succeeded but the proof was rejected.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
: "${PACK_AENEAS_DIR:?Path to the pinned Aeneas release directory}"
: "${PACK_AENEAS_LIB:?Path to the pinned Aeneas Lean release lib/lean directory}"
: "${PACK_LEAN_BIN:?Path to Lean 4.36.0 bin directory}"
out=${RULE_PROOF_OUT:-"$repo/target/rule-source-lean"}
model=crates/compiler/src/v4_materialize/binding
mkdir -p "$out/src/engine" "$out/$(dirname "$model")" "$out/crates/pack/src/v4"
out=$(cd "$out" && pwd)
export PATH="$PACK_LEAN_BIN:$PATH"

nightly=nightly-2026-11-25
sysroot=$(rustc "+$nightly" --print sysroot)
cd "$repo"
RUSTUP_TOOLCHAIN="$nightly" LD_LIBRARY_PATH="$sysroot/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
  CARGO_TARGET_DIR="${PACK_CAPTURE_TARGET:-$out/cargo}" \
  "$PACK_AENEAS_DIR/charon" cargo --preset=aeneas --sysroot default \
  --start-from 'ontokiln_compiler::v4_materialize::binding::bind_atom' \
  --start-from 'ontokiln_compiler::v4_materialize::binding::undo' \
  --start-from 'ontokiln_compiler::v4_materialize::binding::atom_pattern' \
  --start-from 'ontokiln_compiler::v4_materialize::filters::evaluate' \
  --start-from 'ontokiln_compiler::v4_materialize::head::evaluate' \
  --start-from 'ontokiln_compiler::v4_materialize::join::evaluate' \
  --start-from 'ontokiln_compiler::v4_materialize::join::all_pivots' \
  --start-from 'ontokiln_compiler::v4_materialize::frontier::seed' \
  --start-from 'ontokiln_compiler::v4_materialize::index_plan::for_program' \
  --start-from 'ontokiln_compiler::v4_materialize::frontier::advance' \
  --start-from 'ontokiln_compiler::v4_materialize::saturation::checked' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_contract::variable_name' \
  --start-from 'ontokiln_compiler::v4_materialize::slot_plan::allocate' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_batch::traverse' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_admission::validate' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_plan' \
  --start-from 'ontokiln_compiler::v4_materialize::constants::collect' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_text::row' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_text::token' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_ir::frame' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_ir::allows_default' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_ir::allows_constant' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_ir::encode_atom' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_ir::filter_kind' \
  --start-from 'ontokiln_compiler::v4_materialize::rule_ir::fresh_id' \
  --start-from 'ontokiln_compiler::v4_materialize::buckets' \
  --start-from 'ontokiln_compiler::v4_materialize::bucket_key::choose' \
  --start-from 'ontokiln_compiler::v4_materialize::bucket_key::for_row' \
  --start-from 'ontokiln_compiler::v4_materialize::relation::IndexedRelation::new' \
  --start-from 'ontokiln_compiler::v4_materialize::relation::IndexedRelation::insert' \
  --start-from 'ontokiln_compiler::v4_materialize::relation::IndexedRelation::select' \
  --start-from 'ontokiln_compiler::v4_materialize::relation::IndexedRelation::candidates' \
  --start-from 'ontokiln_compiler::v4_materialize::candidates::Candidates::new' \
  --start-from '{core::iter::traits::iterator::Iterator for ontokiln_compiler::v4_materialize::candidates::Candidates}::next' \
  --dest-file "$out/RuleRust.llbc" -- -p ontokiln-compiler --locked
"$PACK_AENEAS_DIR/aeneas" -backend lean -loops-to-rec -dest "$out" "$out/RuleRust.llbc"

lake_paths=$(cd "${PACK_AENEAS_PROJECT:-$PACK_AENEAS_DIR/backends/lean}" && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$PACK_AENEAS_LIB:$lake_paths"
(cd "$out" && lean -o RuleRust.olean RuleRust.lean)
for spec in src/engine/Cost crates/pack/src/v4/Rdf crates/pack/src/v4/RdfImage "${model%/*}/RdfRules" "${model%/*}/Datalog" "${model%/*}/RdfSubstitution" \
    "$model" "${model%/*}/bucket_key" "${model%/*}/relation" "${model%/*}/filters" "${model%/*}/rule_ir"; do
  lean -DwarningAsError=true -o "$out/$spec.olean" "$spec.lean"
done
lean -DwarningAsError=true -o "$out/${model%/*}/constants.olean" "$here/constants.lean"
for proof in ConstantProof RuleBatchProof BindingProof CandidatesProof BucketKeyProof IndexProof RelationProof FilterProof AtomScanProof BucketsProof HeadProof JoinProof PivotProof FrontierProof RoundProof SaturationProof RuleContractProof SlotPlanProof RuleIRProof RuleNamesProof RuleTextProof RulePlanProof RuleAdmissionProof \
    RdfBindingProof RdfGroundProof RdfTerminalProof RdfSaturationProof RdfWitnessProof RdfCodecProof RdfPlanProof; do
  lean -DwarningAsError=true -o "$out/crates/compiler/src/v4_materialize/$proof.olean" \
    "$here/$proof.lean" || exit 41
done
