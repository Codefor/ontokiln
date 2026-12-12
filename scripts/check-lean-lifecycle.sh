#!/usr/bin/env bash
# Run after the rule, wire and manifest checks in the same checkout.
set -euo pipefail
cd "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)"
export PATH="$PACK_LEAN_BIN:$PATH"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
# Lean resolves the shared "crates" module prefix in a single directory.
for source in target/{rule-source-lean,source-wire,source-manifest}; do
  (cd "$source" && find . -name '*.olean*' -exec cp --parents -t "$out" {} +)
done
lake_paths=$(cd "${PACK_AENEAS_PROJECT:-$PACK_AENEAS_DIR/backends/lean}" && lake env printenv LEAN_PATH)
mkdir -p target/source-lifecycle/src/engine
LEAN_PATH="$out:$PACK_AENEAS_LIB:$lake_paths" lean -DwarningAsError=true \
  -o target/source-lifecycle/src/engine/LifecycleProof.olean src/engine/LifecycleProof.lean
