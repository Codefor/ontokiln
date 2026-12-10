#!/usr/bin/env bash
# Re-extract production Rust and check its neighboring Lean specification.
# Exit 41 denotes a rejected proof after successful generation and elaboration.
set -euo pipefail

kind=${1:?Use compiler, wire, dataset, or shacl}
case "$kind" in
  compiler)
    pkg=ontokiln-compiler
    symbol=ontokiln_compiler::v4::term_remap::remap_quad
    module=CompilerRust
    model=crates/compiler/src/v4/term_remap
    proof=crates/compiler/src/v4/TermRemapProof
    ;;
  wire)
    pkg=ontokiln-pack
    symbol=ontokiln_pack::v4::wire_layout::matches_body_size
    module=PackWireRust
    model=crates/pack/src/v4/wire_layout/Spec
    proof=crates/pack/src/v4/wire_layout/Proof
    ;;
  dataset)
    pkg=ontokiln-reasoner
    symbol=ontokiln_reasoner::v4::dataset_route::route
    module=DatasetRust
    model=crates/reasoner/src/v4/dataset_route
    proof=crates/reasoner/src/v4/DatasetRouteProof
    ;;
  shacl)
    pkg=ontokiln
    symbol=ontokiln::shacl::budget::admit
    module=ShaclRust
    model=src/shacl/budget
    proof=src/shacl/BudgetProof
    ;;
  *)
    echo "Unknown proof: $kind" >&2
    exit 2
    ;;
esac

repo=$(git -C "$(dirname "${BASH_SOURCE[0]}")" rev-parse --show-toplevel)
: "${PACK_AENEAS_DIR:?Path to the pinned Aeneas release directory}"
: "${PACK_AENEAS_LIB:?Path to the pinned Aeneas Lean release lib/lean directory}"
: "${PACK_LEAN_BIN:?Path to Lean 4.36.0 bin directory}"
out=${CORE_PROOF_OUT:-"$repo/target/source-$kind"}
mkdir -p "$out/$(dirname "$model")"
out=$(cd "$out" && pwd)
export PATH="$PACK_LEAN_BIN:$PATH"

nightly=nightly-2026-11-25
sysroot=$(rustc "+$nightly" --print sysroot)
cd "$repo"
RUSTUP_TOOLCHAIN="$nightly" LD_LIBRARY_PATH="$sysroot/lib${LD_LIBRARY_PATH:+:$LD_LIBRARY_PATH}" \
  CARGO_TARGET_DIR="${PACK_CAPTURE_TARGET:-$out/cargo}" \
  "$PACK_AENEAS_DIR/charon" cargo --preset=aeneas --sysroot default \
  --start-from "$symbol" --dest-file "$out/$module.llbc" -- -p "$pkg" --lib --locked
"$PACK_AENEAS_DIR/aeneas" -backend lean -loops-to-rec -dest "$out" "$out/$module.llbc"

lake_paths=$(cd "${PACK_AENEAS_PROJECT:-$PACK_AENEAS_DIR/backends/lean}" && lake env printenv LEAN_PATH)
export LEAN_PATH="$out:$PACK_AENEAS_LIB:$lake_paths"
(cd "$out" && lean -o "$module.olean" "$module.lean")
lean -DwarningAsError=true -o "$out/$model.olean" "$model.lean"
lean -DwarningAsError=true "$proof.lean" || exit 41
