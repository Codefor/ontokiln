"""Exercise the actual Cargo build script on private copies of local packages."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
KEY = "ONTOKILN_KERNEL_SHA256"


def run(*args, cwd=ROOT, env=None):
    return subprocess.check_output(args, cwd=cwd, env=env, text=True)


def check(work):
    host = run("rustc", "--print", "host-tuple").strip()
    metadata = json.loads(run("cargo", "metadata", "--locked", "--format-version=1",
                              "--filter-platform", host))
    local = [p for p in metadata["packages"] if p["source"] is None]
    messages = run("cargo", "test", "--locked", "--lib", "--no-run", "--message-format=json")
    events = [json.loads(line) for line in messages.splitlines()]
    script, = [m["filenames"][0] for m in events if m["reason"] == "compiler-artifact"
               and Path(m["target"]["src_path"]) == ROOT / "build.rs"]
    recorded, = [dict(m["env"])[KEY] for m in events
                 if m["reason"] == "build-script-executed" and KEY in dict(m["env"])]
    env = dict(os.environ, RUSTC="rustc", TARGET=host, PROFILE="debug", OPT_LEVEL="0",
               ONTOKILN_BUILD_REVISION="0" * 40)

    def digest():
        lines = run(script, cwd=work, env=env).splitlines()
        hashes = [line.split("=", 2)[2] for line in lines
                  if line.startswith(f"cargo:rustc-env={KEY}=")]
        value, = hashes
        return value

    for name in ["Cargo.toml", "Cargo.lock", "build.rs", "rust-toolchain.toml"]:
        shutil.copyfile(ROOT / name, work / name)
    for name in ["contracts", "src", "crates", "vendor"]:
        shutil.copytree(ROOT / name, work / name, ignore=shutil.ignore_patterns(".git", "target"))
    if len(recorded) != 64 or digest() != recorded:
        raise AssertionError("Cargo and the copied input tree disagree")

    def probe(path, suffix, changes):
        original = path.read_bytes()
        path.write_bytes(original + suffix)
        if (digest() != recorded) != changes:
            raise AssertionError(f"expected digest change={changes} for {path.relative_to(work)}")
        path.write_bytes(original)

    # Look up resolved path dependencies, including transitive patches. A new
    # local dependency outside the hashed roots must also be accounted for.
    for package in local:
        manifest = Path(package["manifest_path"]).relative_to(ROOT)
        probe(work / manifest, b"\n# identity probe\n", True)
        for target in package["targets"]:
            if set(target["kind"]) & {"lib", "bin", "proc-macro", "custom-build"}:
                source = Path(target["src_path"]).relative_to(ROOT)
                probe(work / source, b"\nconst _: () = ();\n", True)
        print("checked", manifest)
    for readme in (work / "vendor").glob("*/README.md"):
        probe(readme, b"\nDocumentation only.\n", False)
    if digest() != recorded:
        raise AssertionError("restoring the sources did not restore the kernel digest")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        check(Path(tmp))
