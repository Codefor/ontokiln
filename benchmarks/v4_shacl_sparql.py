"""Compare two Release builds of v4_shacl_sparql on one Linux CPU."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys
import tempfile


def sample(binary, pack):
    with tempfile.TemporaryFile() as out:
        with subprocess.Popen([binary, pack], stdout=out) as child:
            _, status, usage = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        if child.returncode:
            raise subprocess.CalledProcessError(child.returncode, [binary, pack])
        out.seek(0)
        return {"process_peak_rss_kib": usage.ru_maxrss, **json.load(out)}


def median(samples):
    first = samples[0]["first"]
    return {
        "first": {key: statistics.median(row["first"][key] for row in samples) for key in first},
        "hot": {key: statistics.median(run[key] for row in samples for run in row["hot"])
                for key in first},
        "process_peak_rss_kib": statistics.median(row["process_peak_rss_kib"] for row in samples),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", type=Path, required=True)
    parser.add_argument("--after", type=Path, required=True)
    parser.add_argument("--pairs", type=int, default=15)
    args = parser.parse_args()
    if not sys.platform.startswith("linux") or len(os.sched_getaffinity(0)) != 1:
        parser.error("run on Linux with affinity restricted to one CPU")
    if args.pairs < 3:
        parser.error("at least three measured pairs are required")
    binaries = {"before": args.before.resolve(), "after": args.after.resolve()}
    samples = {key: [] for key in binaries}
    with tempfile.TemporaryDirectory() as root:
        pack = Path(root) / "frozen.pack"
        subprocess.run([binaries["before"], "--build", pack], check=True)
        digest = hashlib.sha256(pack.read_bytes()).hexdigest()
        for round_number in range(args.pairs + 1):
            for key in (reversed(binaries) if round_number % 2 else binaries):
                run = sample(binaries[key], pack)
                if round_number:
                    samples[key].append(run)
    print(json.dumps({
        "pack_sha256": digest,
        "binary_sha256": {key: hashlib.sha256(path.read_bytes()).hexdigest()
                          for key, path in binaries.items()},
        "median": {key: median(rows) for key, rows in samples.items()},
        "samples": samples,
    }, indent=2))


if __name__ == "__main__":
    main()
