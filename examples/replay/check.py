"""Pin trusted context bytes independently of a submitted derivation."""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from wire import MAX_BYTES, ROOT, command, decode


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("context", type=Path)
    parser.add_argument("target", type=Path)
    parser.add_argument("certificate", type=Path)
    parser.add_argument("--limit", type=int, default=64)
    parser.add_argument("--batch", action="store_true", help="verify aligned JSON Lines files")
    runner = parser.add_mutually_exclusive_group()
    runner.add_argument("--direct", action="store_true", help="use lean with an existing LEAN_PATH")
    runner.add_argument("--native", action="store_true", help="use the local lake build ontokiln-replay executable")
    args = parser.parse_args()
    if args.batch:
        from batch import run
        return run(args, generate_proofs=False)
    with TemporaryDirectory() as tmp:
        paths = []
        try:
            for path in (args.context, args.target, args.certificate):
                with path.open("rb") as stream:
                    data = stream.read(MAX_BYTES + 1)
                if len(data) > MAX_BYTES:
                    print("exhausted")
                    return 3
                decode(data)
                if not paths:
                    digest = hashlib.sha256(data).hexdigest()
                snapshot = Path(tmp, str(len(paths)))
                snapshot.write_bytes(data)
                paths.append(snapshot)
        except (ValueError, OSError, RecursionError):
            print("invalid")
            return 1
        # Pass the same bytes that were hashed, even if an input path changes.
        try:
            return subprocess.run(
                [*command(args), *paths, digest, str(args.limit)], cwd=ROOT,
            ).returncode
        except OSError as err:
            print(f"error: {err}", file=sys.stderr)
            return 5


if __name__ == "__main__":
    raise SystemExit(main())
