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
                    "indexed_payload_bytes", "describe_hash_bytes", "manifest_reload_hash_bytes",
                    "probe_bound", "hash_bytes", "hash_count", "bind_count", "hash_scans", "bind_scans",
                    "bind_work", "anchor_reads", "anchor_rows", "governed_derived", "governed_rounds",
                    "rule_peak_bytes", "unique_subjects", "ordered_subjects", "bitmap_bytes", "ordered_bytes",
                    "indexed_work", "ordered_work", "ordered_reads", "optional_rows", "optional_misses",
                    "unique_ends", "optional_bytes", "optional_work", "pinned_refs", "pin_reads",
                    "pin_ops", "pin_work", "filter_misses", "filter_ops", "filter_work",
                    "batch_count", "batch_reads", "batch_quote", "batch_work", "batch_peak",
                    "block_rows", "block_quote", "block_peak", "block_reserved", "block_live", "block_work",
                    "hybrid_count", "hybrid_peak", "hybrid_live",
                    "sample_probes", "sample_total", "sample_peak", "sample_fanout", "sample_rows"):
            changed = copy.deepcopy(rows)
            row, = (r for r in changed if key in r)
            row[key] += 1
            reject(changed, "mismatch " + key)
        changed = copy.deepcopy(rows)
        admission = next((r for r in changed if "admission_quote" in r), None)
        if admission is not None:
            admission["admission_quote"] = admission["admission_work"]
            reject(changed, "admission quote must exceed metered work")
            for key in ("admission_rows", "admission_work", "admission_peak",
                        "admission_low_work", "admission_low_bytes_work", "admission_live"):
                changed = copy.deepcopy(rows)
                row, = (r for r in changed if key in r)
                row[key] += 1
                reject(changed, "mismatch " + key)
        changed = copy.deepcopy(rows)
        triple, = (r for r in changed if "hybrid_work" in r)
        triple["hybrid_work"] = triple["hybrid_cap"] + 1
        reject(changed, "hybrid work outside budget")
        changed = copy.deepcopy(rows)
        pair, = (r for r in changed if "hash_work" in r)
        pair["hash_work"] = pair["bind_work"]
        reject(changed, "hash work outside expected interval")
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
