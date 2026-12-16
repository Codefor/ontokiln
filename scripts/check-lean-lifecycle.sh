#!/usr/bin/env bash
# Run after pack, compiler, rule, wire, manifest, query, dataset and SHACL in one checkout.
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
mkdir -p target/source-lifecycle/{src/engine,src/query,crates/pack/src/v4,crates/compiler/src/v4,crates/compiler/src/v4_materialize,crates/reasoner/src/v4}
export LEAN_PATH="$out:$PACK_AENEAS_LIB:$lake_paths"
# Keep the independently extracted pull loops and their original approvals.
# Audit the same six proof files in both environments.
pulls="$PWD/target/source-pulls"
mkdir -p "$pulls"
(cd target/pack-source-lean && find . -name '*.olean*' -exec cp --parents -t "$pulls" {} +)
CORE_PROOF_OUT="$pulls" scripts/check-lean-source.sh pulls
for ext in lean llbc; do
  cp "$pulls/DatasetRust.$ext" "target/source-lifecycle/GraphProjectionRust.$ext"
done
for module in crates/reasoner/src/v4/{dataset_route,ScanRequest,Probes,GraphProof,IndexedProof,RequestOverlayProof,DynamicProof,CursorProof}; do
  LEAN_PATH="$pulls:$PACK_AENEAS_LIB:$lake_paths" lean -DwarningAsError=true -o "$pulls/$module.olean" "$module.lean"
done
# Both translations derive an anonymous instDiscriminantViewIsize. Load FullPack
# first so Lean assigns distinct names. Compile the exact standalone Dataset
# translation again, with its original Init and Aeneas imports plus FullPack.
lean --setup=scripts/dataset-imports.json -o "$out/DatasetRust.olean" target/source-dataset/DatasetRust.lean
cp "$out"/DatasetRust.olean* target/source-lifecycle/
for module in crates/reasoner/src/v4/{dataset_route,ScanRequest,DeliveryProof,OverlayProof,DispatchProof,Probes,GraphProof,IndexedProof,RequestOverlayProof,InputProof,DynamicProof,PullProof,CursorProof,RoutedProof} \
    crates/pack/src/v4/{RdfWire,RdfIdentity,RdfColumns,RdfCompactProof} \
    crates/compiler/src/v4/{RdfRemapProof,RdfDictionaryProof,RdfSourceProof,RdfGroupedProof} \
    crates/compiler/src/v4_materialize/{RdfExpansionProof,RdfConstantsProof} \
    src/query/{Construct,ConstructRead,ConstructScope,ConstructChain,Mixed,MixedChain} \
    src/engine/{LifecycleProof,ApiProof,RdfDeliveryProof,RdfKernelProof,RdfIdentityProof,GraphDeliveryProof,IndexedDeliveryProof,BudgetDeliveryProof,DerivedReadProof,DerivedChainProof,TemplateProof,ConstructChainProof,MixedChainProof}; do
  lean -DwarningAsError=true -o "$out/$module.olean" "$module.lean"
  cp "$out/$module.olean" "target/source-lifecycle/$module.olean"
done
