#!/usr/bin/env bash
# Pin the same compiler as the other production captures, independent of
# the release used to check the standalone product models.
set -euo pipefail
cd "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)"
out=${CORE_PROOF_OUT:-"$PWD/target/source-rebuild"}
export PATH="$PACK_LEAN_BIN:$PATH"
lake build src.engine.Product src.delivery.RebuildCases
mkdir -p "$out"
cp -R .lake/build/lib/lean/. "$out/"
export LEAN_PATH="$out"
cargo run --locked --quiet --manifest-path scripts/ast-edges/Cargo.toml \
  --target-dir target/ast-edges -- rebuild > "$out/RebuildRust.lean"
(cd "$out" && lean -DwarningAsError=true -o RebuildRust.olean RebuildRust.lean)
if ! lean -DwarningAsError=true -o "$out/src/delivery/RebuildProof.olean" \
    src/delivery/RebuildProof.lean > "$out/rebuild.log" 2>&1; then
  cat "$out/rebuild.log"
  exit 41
fi
