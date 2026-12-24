#!/usr/bin/env bash
# Compile the projections separately. Only a checked counterexample in a
# proof module is eligible for a negative control (exit 41).
set -euo pipefail
cd "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)"
out=${CORE_PROOF_OUT:-"$PWD/target/source-decisions"}
export PATH="$PACK_LEAN_BIN:$PATH"
lake build src.engine.CostCases crates.compiler.src.v4.source_ids crates.pack.src.v4.wire_layout.Spec crates.compiler.src.v4_materialize.Profiles src.engine.ReadContract crates.pack.src.v4.RdfWire src.engine.DecisionCases src.engine.Analysis src.artifact.binding crates.compiler.src.v4_materialize
mkdir -p "$out"
cp -R .lake/build/lib/lean/. "$out/"
export LEAN_PATH="$out"
cargo run --locked --quiet --manifest-path scripts/ast-edges/Cargo.toml \
  --target-dir target/ast-edges -- decisions > "$out/DecisionRust.lean"
(cd "$out" && lean -DwarningAsError=true -o DecisionRust.olean DecisionRust.lean)
matched=0
while read -r _ capture module _; do
  [[ "$capture" == decisions || "$capture" == cost ]] || continue
  [[ -z "${1:-}" || "$1" == "$module" ]] || continue
  matched=$((matched+1))
  mkdir -p "$out/$(dirname "$module")"
  if ! lean -DwarningAsError=true -o "$out/$module.olean" "$module.lean" > "$out/$module.log" 2>&1; then
    cat "$out/$module.log"
    exit 41
  fi
done < scripts/core-contracts.txt
test "$matched" -gt 0
if [[ $# == 0 ]]; then
  python3 -B scripts/test-lean-decisions.py
  python3 -B scripts/check-cost-native.py
  python3 -B scripts/check-materialization-cost.py
fi
