#!/usr/bin/env bash
# Exit 41 means capture and elaboration of the generated module succeeded, but
# the Lean proof itself was rejected. No generated Lean is checked into git.
set -euo pipefail

here=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
repo=$(git -C "$here" rev-parse --show-toplevel)
: "${PACK_AENEAS_DIR:?Path to the pinned Aeneas release directory}"
: "${PACK_AENEAS_LIB:?Path to the pinned Aeneas Lean release lib/lean directory}"
: "${PACK_LEAN_BIN:?Path to Lean 4.36.0 bin directory}"
out=${PACK_PROOF_OUT:-"$repo/target/pack-source-lean"}
mkdir -p "$out/crates/pack/src/v4/"{matching_bounds,matching_kernel}
out=$(cd "$out" && pwd)
export PATH="$PACK_LEAN_BIN:$PATH"

nightly=nightly-2026-11-25
sysroot=$(rustc "+$nightly" --print sysroot)
cd "$repo"
RUSTUP_TOOLCHAIN="$nightly" LD_LIBRARY_PATH="$sysroot/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
  CARGO_TARGET_DIR="${PACK_CAPTURE_TARGET:-$out/cargo}" \
  "$PACK_AENEAS_DIR/charon" cargo --preset=aeneas --sysroot default \
  --start-from 'ontokiln_pack::v4::PackV4::assemble' \
  --start-from 'ontokiln_pack::v4::PackV4::fact_columns' \
  --start-from 'ontokiln_pack::v4::PackV4::matching' \
  --start-from 'ontokiln_pack::v4::PackV4::index_integrity' \
  --start-from 'ontokiln_pack::v4::PackV4::union_triples' \
  --start-from 'ontokiln_pack::v4::provenance::check' \
  --start-from 'ontokiln_pack::v4::bitmap::build' \
  --start-from 'ontokiln_pack::v4::bitmap::check' \
  --start-from '{core::iter::traits::iterator::Iterator for ontokiln_pack::v4::matching_kernel::UnionTriples}::next' \
  --start-from '{core::iter::traits::iterator::Iterator for ontokiln_pack::v4::matching_kernel::Matches}::next' \
  --dest-file "$out/full_pack.llbc" -- -p ontokiln-pack --locked
"$PACK_AENEAS_DIR/aeneas" -backend lean -loops-to-rec -dest "$out" "$out/full_pack.llbc"

lake_paths=$(cd "${PACK_AENEAS_PROJECT:-$PACK_AENEAS_DIR/backends/lean}" && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$PACK_AENEAS_LIB:$lake_paths"
(cd "$out" && lean -o FullPack.olean FullPack.lean)
for model in crates/pack/src/v4/matching_bounds/OrderSpec crates/pack/src/v4/matching crates/pack/src/v4/dataset_union crates/pack/src/v4/Iteration crates/pack/src/v4/Rdf crates/pack/src/v4/RdfRows; do
  lean -o "$out/$model.olean" "$model.lean"
done
lean -DwarningAsError=true -o "$out/crates/pack/src/v4/matching_kernel/Proof.olean" \
  "$here/Proof.lean" || exit 41
lean -DwarningAsError=true -o "$out/crates/pack/src/v4/matching_kernel/IndexProof.olean" \
  "$here/IndexProof.lean" || exit 41
lean -DwarningAsError=true -o "$out/crates/pack/src/v4/matching_kernel/UnionProof.olean" "$here/UnionProof.lean" || exit 41

for proof in BitmapProof ProvenanceProof; do
  lean -DwarningAsError=true -o "$out/crates/pack/src/v4/matching_kernel/$proof.olean" \
    "$here/$proof.lean" || exit 41
done

for dep in crates/pack/src/v4/RdfImage crates/compiler/src/v4_materialize/RdfRules \
    crates/reasoner/src/v4/Algebra src/shacl/RdfPath src/shacl/RdfValidation \
    crates/pack/src/v4/RdfDelivery crates/pack/src/v4/compile_rows crates/pack/src/v4/RdfColumns; do
  mkdir -p "$out/$(dirname "$dep")"
  lean -DwarningAsError=true -o "$out/$dep.olean" "$dep.lean"
done
lean -DwarningAsError=true -o "$out/crates/pack/src/v4/matching_kernel/RdfQueryProof.olean" \
  "$here/RdfQueryProof.lean" || exit 41
lean -DwarningAsError=true -o "$out/crates/pack/src/v4/matching_kernel/StoredProof.olean" \
  "$here/StoredProof.lean" || exit 41
lean -DwarningAsError=true -o "$out/crates/pack/src/v4/transfer.olean" crates/pack/src/v4/transfer.lean
lean -DwarningAsError=true -o "$out/crates/pack/src/v4/matching_kernel/ColumnsProof.olean" \
  "$here/ColumnsProof.lean" || exit 41
