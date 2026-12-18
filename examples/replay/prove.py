"""Publish a Rust-generated certificate on stdout only after Lean accepts it."""
import argparse
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from wire import MAX_BYTES

HERE = Path(__file__).resolve().parent


def pin(root, request):
    paths = [root / "context.json", root / "target.json"]
    for path, data in zip(paths, request):
        path.write_bytes(data)
    return paths


def prove(args):
    # Both processes see the same request, even if a caller replaces a file
    # during generation. The target and context never come from the proof.
    request = []
    for source in (args.context, args.target):
        with source.open("rb") as stream:
            data = stream.read(MAX_BYTES + 1)
        if len(data) > MAX_BYTES:
            print("exhausted", file=sys.stderr)
            return 3
        request.append(data)

    limit = ["--limit", str(args.limit)]
    with TemporaryDirectory() as tmp:
        generate = [args.binary.resolve(), *pin(Path(tmp), request), *limit]
        if args.load_pack is not None:
            generate.extend(["--load-pack", args.load_pack])
        with subprocess.Popen(generate, stdout=subprocess.PIPE) as producer:
            proof = producer.stdout.read(MAX_BYTES + 1)
            if len(proof) > MAX_BYTES:
                producer.kill()
                print("exhausted", file=sys.stderr)
                return 3
            if producer.wait():
                return producer.returncode

    # Never reuse paths the generator could have edited. Recreate the exact
    # caller-selected inputs after generation, in a fresh directory.
    with TemporaryDirectory() as tmp:
        candidate = Path(tmp) / "candidate.json"
        candidate.write_bytes(proof)
        inputs = pin(Path(tmp), request)
        verify = [sys.executable, HERE / "check.py", *inputs, candidate, *limit]
        if args.direct:
            verify.append("--direct")
        elif args.native:
            verify.append("--native")
        result = subprocess.run(verify, stdout=subprocess.PIPE)
    if result.returncode or result.stdout.strip() != b"accepted":
        sys.stderr.buffer.write(result.stdout)
        return result.returncode or 5
    sys.stdout.buffer.write(proof)
    print("accepted", file=sys.stderr)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("context", type=Path)
    parser.add_argument("target", type=Path)
    parser.add_argument("--binary", type=Path,
                        default=HERE.parents[1] / "target/debug/examples/derive")
    parser.add_argument("--load-pack", type=Path)
    parser.add_argument("--limit", type=int, default=64)
    parser.add_argument("--batch", action="store_true", help="prove a JSON Lines file of targets")
    runner = parser.add_mutually_exclusive_group()
    runner.add_argument("--direct", action="store_true", help="use lean with an existing LEAN_PATH")
    runner.add_argument("--native", action="store_true", help="use the local lake build ontokiln-replay executable")
    args = parser.parse_args()
    if args.batch:
        from batch import run
        return run(args, generate_proofs=True)
    try:
        return prove(args)
    except OSError as err:
        print(f"error: {err}", file=sys.stderr)
        return 5


if __name__ == "__main__":
    raise SystemExit(main())
