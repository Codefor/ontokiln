#!/usr/bin/env bash
# Run after pack, compiler, rule, wire, manifest, query and SHACL in the same checkout.
set -euo pipefail
cd "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)"
export PATH="$PACK_LEAN_BIN:$PATH"
scripts/check-lean-api.sh
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
lake_paths=$(cd "${PACK_AENEAS_PROJECT:-$PACK_AENEAS_DIR/backends/lean}" && lake env printenv LEAN_PATH)
# QueryRust and ShaclRust define overlapping generated Rust symbols.
# Prove validation separately, sharing only the pure report specification.
shacl="$PWD/target/source-shacl"
(cd target/source-api && find . -name '*.olean*' -exec cp --parents -t "$shacl" {} +)
LEAN_PATH="$shacl:$PACK_AENEAS_LIB:$lake_paths" lean -DwarningAsError=true \
  -o "$shacl/src/engine/ValidateProof.olean" src/engine/ValidateProof.lean
# Lean resolves the shared "crates" module prefix in a single directory.
for source in target/{rule-source-lean,source-compiler,source-wire,source-manifest,source-query,source-api,pack-source-lean}; do
  (cd "$source" && find . -name '*.olean*' -exec cp --parents -t "$out" {} +)
done
(cd "$shacl" && cp --parents src/shacl/report.olean* "$out")
mkdir -p target/source-lifecycle/{src/engine,crates/pack/src/v4,crates/compiler/src/v4,crates/compiler/src/v4_materialize,crates/reasoner/src/v4}
export LEAN_PATH="$out:$PACK_AENEAS_LIB:$lake_paths"
# DatasetRust and FullPack both translate the Pack view enum. Re-extract
# binding, projection and overlay callbacks without rewriting either IR.
nightly=nightly-2026-11-25
sysroot=$(rustc "+$nightly" --print sysroot)
RUSTUP_TOOLCHAIN="$nightly" LD_LIBRARY_PATH="$sysroot/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
  CARGO_TARGET_DIR="${PACK_CAPTURE_TARGET:-$out/cargo}" \
  "$PACK_AENEAS_DIR/charon" cargo --preset=aeneas --sysroot default \
  --start-from ontokiln_reasoner::v4::delivery::bound \
  --start-from ontokiln_reasoner::v4::delivery::project \
  --start-from ontokiln_reasoner::v4::overlay::matches \
  --start-from ontokiln_reasoner::v4::overlay::base \
  --dest-file "$out/GraphProjectionRust.llbc" -- -p ontokiln-reasoner --lib --locked
"$PACK_AENEAS_DIR/aeneas" -backend lean -loops-to-rec -dest "$out" "$out/GraphProjectionRust.llbc"
(cd "$out" && lean -o GraphProjectionRust.olean GraphProjectionRust.lean)
cp "$out"/GraphProjectionRust.{llbc,lean,olean*} target/source-lifecycle/
for module in crates/reasoner/src/v4/{dataset_route,ScanRequest,Probes,GraphProof,IndexedProof,RequestOverlayProof,DynamicProof} \
    crates/pack/src/v4/{RdfWire,RdfIdentity,RdfColumns,RdfCompactProof} \
    crates/compiler/src/v4/{RdfRemapProof,RdfDictionaryProof,RdfSourceProof,RdfGroupedProof} \
    crates/compiler/src/v4_materialize/{RdfExpansionProof,RdfConstantsProof} \
    src/engine/{LifecycleProof,ApiProof,RdfDeliveryProof,RdfKernelProof,RdfIdentityProof,GraphDeliveryProof,IndexedDeliveryProof}; do
  lean -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
  cp "$out/$module.olean" "target/source-lifecycle/$module.olean"
done
