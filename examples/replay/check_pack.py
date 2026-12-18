"""Check a saved Pack witness in Rust and replay its IRI steps in Lean."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from wire import MAX_BYTES, ROOT, decode


def read(path):
    with path.open("rb") as stream:
        data = stream.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise OverflowError
    decode(data)
    return data


def iri(term):
    if not isinstance(term, str) or not term.startswith("<") or not term.endswith(">"):
        raise NotImplementedError
    return term[1:-1]


def fact(row):
    g, s, p, o = row
    return [None if g is None else iri(g), iri(s), iri(p), iri(o)]


def project(step):
    row = fact(step["fact"])
    if step["kind"] == "asserted":
        return {"document": step["document_id"], "fact": row}
    if step["kind"] != "apply":
        raise ValueError
    bindings = []
    for name, value in step["bindings"]:
        if not name.startswith("?"):
            raise ValueError
        bindings.append([name[1:], iri(value)])
    return {"rule": step["rule"], "refs": step["refs"], "bindings": sorted(bindings), "fact": row}


def check(args):
    # Freeze the same submitted proof and the independently chosen goal for
    # both processes. Rust checks Pack and document digests against the supplied artifact.
    context, goal, saved = map(read, (args.context, args.goal, args.witness))
    with TemporaryDirectory() as tmp:
        target, proof = Path(tmp, "goal"), Path(tmp, "witness")
        target.write_bytes(goal)
        proof.write_bytes(saved)
        cmd = [args.binary, "inspect", "--pack", args.pack, "--explain", target, "--verify", proof]
        if args.rules:
            cmd.extend(["--rules", args.rules])
        if args.manifest:
            cmd.extend(["--manifest", args.manifest])
        result = subprocess.run(cmd, stdout=subprocess.PIPE)
        if result.returncode or decode(result.stdout).get("status") != "verified":
            print("pack-check-failed")
            return 5

    # Use the caller's original context bytes, never the candidate's leaves
    # as the trusted source set. Reuse every submitted reference and binding.
    steps = [project(step) for step in decode(saved)["proof"]["steps"]]
    certificate = {"sha256": hashlib.sha256(context).hexdigest(), "steps": steps}
    with TemporaryDirectory() as tmp:
        ctx, target, proof = [Path(tmp, name) for name in ("inputs", "target", "certificate")]
        ctx.write_bytes(context)
        target.write_text(json.dumps(fact(decode(goal))), encoding="utf-8")
        proof.write_text(json.dumps(certificate), encoding="utf-8")
        cmd = [sys.executable, Path(__file__).with_name("check.py"), ctx, target, proof]
        if args.direct:
            cmd.append("--direct")
        elif args.native:
            cmd.append("--native")
        return subprocess.run(cmd).returncode


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("context", "goal", "witness"):
        parser.add_argument(key, type=Path)
    parser.add_argument("--pack", type=Path, required=True)
    parser.add_argument("--rules", type=Path)
    parser.add_argument("--manifest", type=Path)
    parser.add_argument("--binary", type=Path, default=ROOT / "target/debug/ontokiln")
    runner = parser.add_mutually_exclusive_group()
    runner.add_argument("--native", action="store_true")
    runner.add_argument("--direct", action="store_true")
    try:
        sys.exit(check(parser.parse_args()))
    except (KeyError, TypeError, ValueError, RecursionError):
        print("invalid")
        sys.exit(1)
    except NotImplementedError:
        print("unsupported")
        sys.exit(2)
    except OverflowError:
        print("exhausted")
        sys.exit(3)
    except OSError as err:
        print(f"error: {err}", file=sys.stderr)
        sys.exit(5)
