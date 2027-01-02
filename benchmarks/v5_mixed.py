"""Run v5_mixed in isolated temporary storage with a Linux address space cap."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import resource
import subprocess
import tempfile


def measure(binary, facts, mib):
    def guard():
        cap = mib * 1024 * 1024
        resource.setrlimit(resource.RLIMIT_AS, (cap, cap))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    with tempfile.TemporaryDirectory() as tmp:
        process = subprocess.run([str(binary.resolve()), str(facts)],
                                 env={**os.environ, "TMPDIR": tmp, "RAYON_NUM_THREADS": "4"},
                                 text=True, capture_output=True, preexec_fn=guard)
    rows = [json.loads(line) for line in process.stdout.splitlines()]
    result = {"binary_sha256": hashlib.sha256(binary.read_bytes()).hexdigest(),
              "facts": facts, "address_limit_mib": mib, "returncode": process.returncode,
              "peak_rss_kib": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
              "events": rows}
    if process.returncode:
        result["failure"] = process.stderr.replace(tmp, "<tmp>")[:300]
    else:
        assert len(rows) == 3 and rows[-1]["status"] == "pass"
        assert rows[0]["physical_asserted"] == facts and rows[1]["quads"] == facts // 1000 * 1190
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("facts", type=int)
    parser.add_argument("--address-mib", type=int, default=6000)
    args = parser.parse_args()
    report = measure(args.binary, args.facts, args.address_mib)
    print(json.dumps(report, sort_keys=True))
    raise SystemExit(int(report["returncode"] != 0))
