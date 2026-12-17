#!/usr/bin/env bash
set -euo pipefail
cd "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)"
out=${CORE_PROOF_OUT:-"$PWD/target/source-api"}
mkdir -p "$out/src/engine"
export PATH="$PACK_LEAN_BIN:$PATH" LEAN_PATH="$out"
cargo run --locked --quiet --manifest-path scripts/ast-edges/Cargo.toml \
  --target-dir target/ast-edges -- api "$@" >"$out/ApiRust.lean"
lean -DwarningAsError=true -o "$out/src/engine/routes.olean" src/engine/routes.lean
(cd "$out" && lean -DwarningAsError=true -o ApiRust.olean ApiRust.lean)
if ! lean -DwarningAsError=true -o "$out/src/engine/RoutesProof.olean" src/engine/RoutesProof.lean >"$out/routes.log" 2>&1; then
  cat "$out/routes.log"
  # A parse/import/tool failure is not evidence of a rejected route.
  if [[ -n ${EXPECTED_ROUTE:-} ]] && grep -Fq "$EXPECTED_ROUTE := false" "$out/ApiRust.lean" &&
      grep -Fq "extracted.$EXPECTED_ROUTE = true" "$out/routes.log" &&
      grep -Fq "is false" "$out/routes.log"; then
    exit 41
  fi
  exit 1
fi
