"""Pin trusted context bytes independently of a submitted derivation."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def reject_number(_):
    raise ValueError("only integer references are supported")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("context", type=Path)
    parser.add_argument("target", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--limit", type=int, default=64)
    parser.add_argument("--direct", action="store_true", help="use lean with an existing LEAN_PATH")
    args = parser.parse_args()
    command = ["lean"] if args.direct else ["lake", "env", "lean"]
    with TemporaryDirectory() as tmp:
        paths = []
        try:
            for path in (args.context, args.target, args.certificate):
                with path.open("rb") as stream:
                    data = stream.read(65537)
                if len(data) > 65536:
                    print("exhausted")
                    return 3
                json.loads(data.decode("utf-8"), object_pairs_hook=unique,
                           parse_float=reject_number, parse_constant=reject_number)
                if not paths:
                    digest = hashlib.sha256(data).hexdigest()
                snapshot = Path(tmp, str(len(paths)))
                snapshot.write_bytes(data)
                paths.append(snapshot)
        except (ValueError, OSError, RecursionError):
            print("invalid")
            return 1
        # Pass the same bytes that were hashed, even if an input path changes.
        return subprocess.run(
            [*command, "--run", "examples/Replay.lean", *paths, digest, str(args.limit)],
            cwd=Path(__file__).resolve().parents[2],
        ).returncode


if __name__ == "__main__":
    raise SystemExit(main())
