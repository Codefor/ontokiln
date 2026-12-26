"""Compare Release CLI serialization on a fixed Pack using paired Linux samples."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile
import time

ROOTS = 384
LEAVES = 4096
CASES = (
    ("grouped", "SELECT ?r WHERE { ?r <urn:root> ?k . ?k <urn:leaf> ?v }",
     ROOTS * 12, ROOTS * LEAVES, True),
    ("flat", "SELECT ?v WHERE { <urn:key> <urn:leaf> ?v }", LEAVES * 4, LEAVES, False),
)


def build_pack(root, binary):
    data = root / "data"
    data.mkdir()
    with (data / "fixture.nt").open("w") as f:
        for run in range(ROOTS):
            f.write(f"<urn:r{run:04d}> <urn:root> <urn:key> .\n")
        for leaf in range(LEAVES):
            f.write(f"<urn:key> <urn:leaf> <urn:v{leaf:04d}> .\n")
    pack = root / "data.pack"
    result = subprocess.check_output(
        [binary, "build", "--sources", data, "--pack", pack, "--profile", "no-rules-v1"]
    )
    if json.loads(result)["explicit_facts"] != ROOTS + LEAVES:
        raise ValueError("wrong fixture size")
    return pack


def sample(binary, pack, query, memory, expected_rows, grouped):
    args = [binary, "query", "--pack", pack, "--query", query, "--max-work", "1000000000",
            "--max-memory-bytes", str(memory), "--analyze"]
    with tempfile.TemporaryFile() as out, tempfile.TemporaryFile() as err:
        start = time.monotonic()
        with subprocess.Popen(args, stdout=out, stderr=err) as child:
            _, status, rss = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        elapsed = (time.monotonic() - start) * 1000
        err.seek(0)
        if child.returncode:
            raise RuntimeError(err.read(4096))
        receipt = json.load(err)
        costs = receipt["usage"]
        if (receipt["forecast"]["bind"]["grouped"] != grouped or receipt["selected"] != "bind"
                or costs["solutions"] != expected_rows or costs["peak_bytes"] != memory):
            raise ValueError(receipt)
        out.seek(0)
        answer_hash = hashlib.file_digest(out, "sha256").hexdigest()
    return (elapsed, rss.ru_maxrss), {
        "answer_sha256": answer_hash, "work": costs["work"], "peak_bytes": costs["peak_bytes"],
    }


def compare(root, binaries):
    pack = build_pack(root, binaries["before"])
    print(json.dumps({"facts": ROOTS + LEAVES, "pack_sha256": hashlib.sha256(pack.read_bytes()).hexdigest()}))
    for name, text, memory, expected_rows, grouped in CASES:
        query = root / "query.rq"
        query.write_text(text)
        baseline = None
        observations = {key: [] for key in binaries}
        for i in range(8):
            for key in (reversed(binaries) if i % 2 else binaries):
                metric, proof = sample(binaries[key], pack, query, memory, expected_rows, grouped)
                if baseline is None:
                    baseline = proof
                if baseline != proof:
                    raise ValueError(f"{name}: results or measured work changed")
                if i:
                    observations[key].append(metric)
        print(json.dumps({
            "case": name, "rows": expected_rows, **baseline, "samples": observations,
            "wall_ms": {k: statistics.median(x[0] for x in v) for k, v in observations.items()},
            "peak_rss_kib": {k: statistics.median(x[1] for x in v) for k, v in observations.items()},
        }), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--after", type=Path, required=True)
    args = parser.parse_args()
    if not sys.platform.startswith("linux"):
        parser.error("wait4 peak RSS units require Linux")
    with tempfile.TemporaryDirectory() as directory:
        compare(Path(directory), {"before": args.before.resolve(), "after": args.after.resolve()})


if __name__ == "__main__":
    main()
