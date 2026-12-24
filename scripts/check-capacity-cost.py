"""Replay a v4_capacity --serial-reload log and require named Lean rejections."""
import argparse
import copy
import json
from pathlib import Path
import subprocess
import tempfile

CHECKER = Path(".lake/build/bin/ontokiln-check-cost")


def verify(path, facts):
    subprocess.run([CHECKER, str(facts), path], check=True)
    rows = [json.loads(line) for line in path.read_text().splitlines() if line]
    with tempfile.TemporaryDirectory() as tmp:
        mutated = Path(tmp) / "mutant.jsonl"

        def reject(changed, reason):
            mutated.write_text("".join(json.dumps(r) + "\n" for r in changed))
            result = subprocess.run([CHECKER, str(facts), mutated], capture_output=True, text=True)
            if result.returncode != 1 or result.stderr.strip() != reason:
                raise RuntimeError(f"{reason} was not rejected as expected: {result}")
            print("Rejected:", reason)

        for key in ("closure", "dictionary_bytes", "predicted_pack_bytes", "compact_limit_bytes",
                    "indexed_payload_bytes", "describe_hash_bytes", "manifest_reload_hash_bytes"):
            changed = copy.deepcopy(rows)
            row, = (r for r in changed if key in r)
            row[key] += 1
            reject(changed, "mismatch " + key)
        changed = copy.deepcopy(rows)
        inventory, = (r for r in changed if "inventory" in r)
        inventory["inventory"]["bytes"] -= 1
        reject(changed, "mismatch bytes")
        reject(rows[:-1], "expected exactly one status record")
        reject(rows + [inventory], "expected exactly one inventory record")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("facts", type=int)
    parser.add_argument("path", type=Path)
    args = parser.parse_args()
    verify(args.path, args.facts)
