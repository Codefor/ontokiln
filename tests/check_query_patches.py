"""Run the same binding tests against the original sources with Cargo.lock fixed."""
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parents[1]
ARCHIVES = {
    "spareval-0.2.9": "072b1b44c9003e54a7b0817b65ce156d94ab46250dcefe0f24a9b3cc4020c1c6",
    "sparopt-0.3.9": "8c1d1327a49bef5f6f294a2ddcf01635c5449a0654e9a35d3f50d7a45e4ecc78",
}
ANSWERS = {
    "filter_only_inputs_and_bound_preserve_public_columns_and_term_equality",
    "integer_arithmetic_beyond_i64_preserves_terms_and_unbound_rows",
    "parameters_values_and_derived_overlay_keep_the_existing_api",
    "scopes_optional_union_minus_exists_and_aggregates_match_fixed_answers",
}
COST = "nested_lateral_rhs_uses_left_bindings_without_repeated_full_scans"


def control(tmp, archives):
    work = tmp / "workspace"
    work.mkdir()
    for item in ("build.rs", "Cargo.lock", "Cargo.toml", "rust-toolchain.toml"):
        shutil.copyfile(ROOT / item, work / item)
    for item in ("src", "crates", "contracts", "vendor", "tests"):
        shutil.copytree(ROOT / item, work / item, ignore=shutil.ignore_patterns(".git", "target"))

    # Keep manifests and the dependency graph identical. These packages use
    # each other's planner API, so restore the pair as a unit.
    for package, pin in ARCHIVES.items():
        archive = archives / (package + ".crate")
        if hashlib.sha256(archive.read_bytes()).hexdigest() != pin:
            raise ValueError(f"wrong upstream archive: {archive}")
        with tarfile.open(archive) as tar:
            tar.extractall(tmp, filter="data")
        src = work / "vendor" / package.split("-")[0] / "src"
        shutil.rmtree(src)
        shutil.copytree(tmp / package / "src", src)

    # The published QueryableDataset has no execution_probe method. Remove
    # that method from the experimental adapter in this disposable copy.
    # Keep the two restored upstream trees and the ordinary query path intact.
    adapter = work / "crates/reasoner/src/v4/controlled.rs"
    source = adapter.read_text()
    start = source.index("    fn execution_probe(")
    end = source.index("    fn internalize_term(", start)
    if source[start:end].count("    fn ") != 1:
        raise ValueError("review upstream control adapter boundary")
    # The original writer has no depth option. The upstream controls use
    # shallow queries and exercise answers and budgets independently of it.
    source = source[:start] + source[end:]
    bounded = "explanation.write_in_json_with_max_depth(&mut bytes, 48)?;"
    if source.count(bounded) != 1:
        raise ValueError("review upstream explanation adapter boundary")
    adapter.write_text(source.replace(bounded, "explanation.write_in_json(&mut bytes)?;"))

    # Path packages of the same version must not share incremental artifacts.
    env = dict(os.environ, CARGO_TARGET_DIR=str(tmp / "target"), CARGO_INCREMENTAL="0",
               CARGO_PROFILE_TEST_DEBUG="0", ONTOKILN_BUILD_REVISION="0" * 40)
    args = ["cargo", "test", "--locked", "--test", "v4_bindings"]
    subprocess.run([*args, "--no-run"], cwd=work, env=env, check=True)
    result = subprocess.run([*args, "--", "--test-threads=1", "--color=never"],
                            cwd=work, env=env, text=True, capture_output=True)
    failures = {line.split()[1] for line in result.stdout.splitlines()
                if line.startswith("test ") and line.endswith(" ... FAILED")}
    if (result.returncode != 101 or failures != ANSWERS | {COST}
            or "rows visited for 64 linked entities" not in result.stdout):
        raise SystemExit(f"unexpected query control results\n{result.stderr}\n{result.stdout}")
    print(f"Confirmed {len(ANSWERS)} answer regressions and one separate visit-limit regression.")

    # A zero join budget must stop a scan-free COUNT. With the original
    # evaluator no probe runs, so the very first 4 x 3 case leaks a result.
    name = "join_and_plan_limits_stop_a_scan_free_count_before_publication"
    result = subprocess.run(
        ["cargo", "test", "--locked", "--test", "v4_controlled", name,
         "--", "--exact", "--test-threads=1", "--color=never"],
        cwd=work, env=env, text=True, capture_output=True)
    if (result.returncode != 101 or f"test {name} ... FAILED" not in result.stdout
            or "left: Complete" not in result.stdout or "right: JoinBudgetExceeded" not in result.stdout):
        raise SystemExit(f"unexpected join control results\n{result.stderr}\n{result.stdout}")
    print("Confirmed that a zero join budget requires the evaluator probe.")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 tests/check_query_patches.py ARCHIVE_DIRECTORY")
    with tempfile.TemporaryDirectory() as directory:
        control(Path(directory), Path(sys.argv[1]))
