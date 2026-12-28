#!/usr/bin/env bash
# Compile the projections separately. Only a checked counterexample in a
# proof module is eligible for a negative control (exit 41).
set -euo pipefail
cd "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)"
out=${CORE_PROOF_OUT:-"$PWD/target/source-decisions"}
export PATH="$PACK_LEAN_BIN:$PATH"
lake build crates.compiler.src.v4.BuildBudget crates.compiler.src.v4.WordOrderCases crates.compiler.src.v4.SourceSpellingCases crates.pack.src.v4.ValidationBudget crates.compiler.src.v4.frozen_input.Spec src.engine.CostCases src.shacl.budget crates.compiler.src.v4.source_ids crates.pack.src.v4.wire_layout.Spec crates.compiler.src.v4_materialize.Profiles crates.compiler.src.v4_materialize.RuleVocabularyCases src.engine.ReadContract crates.pack.src.v4.RdfWire crates.pack.src.v4.dataset_union src.engine.DecisionCases src.engine.Analysis src.artifact.binding crates.compiler.src.v4_materialize crates.pack.src.v4.DictionaryStream crates.pack.src.v4.StreamWire src.artifact.StreamBinding crates.reasoner.src.v4.RuntimeBudget crates.reasoner.src.v4.PublicOutput
mkdir -p "$out"
cp -R .lake/build/lib/lean/. "$out/"
export LEAN_PATH="$out"
cargo run --locked --quiet --manifest-path scripts/ast-edges/Cargo.toml \
  --target-dir target/ast-edges -- decisions > "$out/DecisionRust.lean"
(cd "$out" && lean -DwarningAsError=true -o DecisionRust.olean DecisionRust.lean)
matched=0
while read -r _ capture module _; do
  [[ "$capture" == decisions || "$capture" == cost ]] || continue
  if [[ -n "${1:-}" && "$1" != "$module" ]]; then
    # The composed request theorem imports earlier cost proofs. Recompile
    # those dependencies against the same projection on an isolated mutant.
    [[ "$capture" == cost ]] && grep -Fxq "import ${module//\//.}" "$1.lean" || continue
  else
    matched=$((matched+1))
  fi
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
