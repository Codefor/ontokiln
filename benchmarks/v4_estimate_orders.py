#!/usr/bin/env python3
"""Build the frozen 100,000-assertion orders Pack used by estimator acceptance."""

import argparse
import json
from pathlib import Path
import subprocess

from kernel_baseline import digest_file, generate


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("directory", type=Path)
    args = parser.parse_args()
    directory = args.directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    corpus = generate(directory, 100_000, "kernel")
    source = corpus["files"][0]
    if (
        source["file"] != "input/data.nt"
        or source["sha256"]
        != "30df37b03b5327e96a2a045c37867dba2ff58a8053bd4f8714383c0069b5d251"
    ):
        raise ValueError("frozen order source changed")
    sources = directory / "sources.json"
    sources.write_text(
        json.dumps([{
            "path": str(directory / source["file"]),
            "document_id": corpus["source_document_id"],
            "format": "ntriples",
            "base_iri": None,
            "expected_sha256": source["sha256"],
        }]),
        encoding="utf8",
    )
    pack = directory / "orders.pack"
    build = subprocess.run(
        [str(args.binary.resolve()), "build", "--sources", str(sources),
         "--rules", str(directory / "rules.json"), "--profile", "rdfs-supported-v1",
         "--pack", str(pack)],
        stdout=subprocess.PIPE,
        text=True,
        check=True,
    )
    receipt = json.loads(build.stdout)
    if receipt["explicit_facts"] != 100_000 or receipt["quads"] != 186_240:
        raise ValueError("frozen order Pack cardinality changed")
    print(json.dumps({"source_sha256": source["sha256"], "pack_sha256": digest_file(pack)}))


if __name__ == "__main__":
    main()
