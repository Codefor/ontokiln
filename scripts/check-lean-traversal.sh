#!/usr/bin/env bash
set -euo pipefail
cd "$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)"
out=${CORE_PROOF_OUT:-"$PWD/target/source-traversal"}
dir=crates/reasoner/src/parameters
mkdir -p "$out/$dir"
export PATH="$PACK_LEAN_BIN:$PATH" LEAN_PATH="$out"
cargo run --locked --quiet --manifest-path scripts/ast-edges/Cargo.toml \
  --target-dir target/ast-edges >"$out/VisitorRust.lean"
lean -DwarningAsError=true -o "$out/$dir/traversal.olean" "$dir/traversal.lean"
(cd "$out" && lean -o VisitorRust.olean VisitorRust.lean)
lean -DwarningAsError=true -o "$out/$dir/TraversalProof.olean" "$dir/TraversalProof.lean" || exit 41

dir=crates/compiler/src/v4/blank_scope
mkdir -p "$out/$dir"
cargo run --locked --quiet --manifest-path scripts/ast-edges/Cargo.toml \
  --target-dir target/ast-edges -- blank-scope >"$out/BlankWalkRust.lean"
lean -DwarningAsError=true -o "$out/$dir/Walk.olean" "$dir/Walk.lean"
(cd "$out" && lean -o BlankWalkRust.olean BlankWalkRust.lean)
lean -DwarningAsError=true -o "$out/$dir/WalkProof.olean" "$dir/WalkProof.lean" || exit 41
