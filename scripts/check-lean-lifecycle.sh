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
# Capture the same view-free iterator code used by the isolated Rust controls.
CORE_PROOF_OUT="$out" scripts/check-lean-source.sh pulls
cp "$out"/GraphProjectionRust.{llbc,lean,olean*} target/source-lifecycle/
cp "$out"/crates/reasoner/src/v4/PullProof.olean target/source-lifecycle/crates/reasoner/src/v4/
for module in crates/reasoner/src/v4/{dataset_route,ScanRequest,Probes,GraphProof,IndexedProof,RequestOverlayProof,DynamicProof,CursorProof} \
    crates/pack/src/v4/{RdfWire,RdfIdentity,RdfColumns,RdfCompactProof} \
    crates/compiler/src/v4/{RdfRemapProof,RdfDictionaryProof,RdfSourceProof,RdfGroupedProof} \
    crates/compiler/src/v4_materialize/{RdfExpansionProof,RdfConstantsProof} \
    src/engine/{LifecycleProof,ApiProof,RdfDeliveryProof,RdfKernelProof,RdfIdentityProof,GraphDeliveryProof,IndexedDeliveryProof}; do
  lean -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
  cp "$out/$module.olean" "target/source-lifecycle/$module.olean"
done
