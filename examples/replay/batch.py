"""One frozen context, one optional Rust invocation and one Lean invocation."""
import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from wire import MAX_BYTES, ROOT, command, decode

MAX_FILE = 16 * 1024 * 1024
MAX_ROWS = 1024
REJECTIONS = ("invalid", "unsupported", "exhausted")


class BatchError(Exception):
    def __init__(self, status):
        self.status = status


def read(path):
    with path.open("rb") as stream:
        data = stream.read(MAX_FILE + 1)
    if len(data) > MAX_FILE:
        raise BatchError(3)
    return data


def lines(data):
    if not data:
        raise BatchError(1)
    # Count before splitting, including an empty physical line as one item.
    if data.count(b"\n") + int(not data.endswith(b"\n")) > MAX_ROWS:
        raise BatchError(3)
    return data.removesuffix(b"\n").split(b"\n")


def generate(args, context, targets):
    with TemporaryDirectory() as tmp:
        ctx, goals = Path(tmp, "context"), Path(tmp, "goals")
        ctx.write_bytes(context)
        goals.write_bytes(targets)
        cmd = [args.binary.resolve(), ctx, goals, "--batch", "--limit", str(args.limit)]
        if args.load_pack is not None:
            cmd.extend(["--load-pack", args.load_pack])
        with subprocess.Popen(cmd, stdout=subprocess.PIPE) as producer:
            output = producer.stdout.read(MAX_FILE + 1)
            if len(output) > MAX_FILE:
                producer.kill()
                raise BatchError(3)
            code = producer.wait()
            if code:
                raise BatchError(code if code in range(1, 6) else 5)
    return output


def validate_row(data, generated=False):
    if len(data) > MAX_BYTES:
        return "exhausted"
    try:
        obj = decode(data)
    except (ValueError, RecursionError):
        return "invalid"
    # A generator can report only failures. It never supplies an acceptance.
    if generated and isinstance(obj, dict) and list(obj) == ["error"]:
        if obj["error"] in (*REJECTIONS, "not-found"):
            return obj["error"]
        return "invalid"
    return None


def verify(args, context, goals, proofs, generated):
    if len(goals) != len(proofs):
        raise BatchError(1)
    rejected = [validate_row(g) or validate_row(p, generated)
                for g, p in zip(goals, proofs)]
    # Keep indices stable even for malformed UTF-8 or duplicate JSON keys.
    # Never expose these rows to a different JSON decoder as valid input.
    with TemporaryDirectory() as tmp:
        ctx, targets, certs = (Path(tmp, name) for name in ("context", "goals", "proofs"))
        ctx.write_bytes(context)
        for path, rows in ((targets, goals), (certs, proofs)):
            path.write_bytes(b"\n".join(b"0" if err else row
                                       for row, err in zip(rows, rejected)))
        digest = hashlib.sha256(context).hexdigest()
        job = subprocess.run([*command(args), "--batch", ctx, targets, certs, digest, str(args.limit)],
                             cwd=ROOT, stdout=subprocess.PIPE)
    if not job.stdout:
        raise BatchError(job.returncode if job.returncode in (1, 2, 3) else 5)
    verdicts = job.stdout.decode("ascii").splitlines()
    if len(verdicts) != len(goals) or any(v not in ("accepted", *REJECTIONS) for v in verdicts):
        raise BatchError(5)
    if job.returncode != int(any(v != "accepted" for v in verdicts)):
        raise BatchError(5)
    return [error or verdict for error, verdict in zip(rejected, verdicts)]


def run(args, *, generate_proofs):
    try:
        context = read(args.context)
        decode(context)
        targets = read(args.target)
        goals = lines(targets)
        # Only send the producer private copies of the two input files.
        # Verification starts with the original bytes, in a new directory.
        data = generate(args, context, targets) if generate_proofs else read(args.certificate)
        proofs = lines(data)
        verdicts = verify(args, context, goals, proofs, generate_proofs)
    except BatchError as e:
        label = ("", *REJECTIONS, "not-found", "error")[e.status]
        print(f"batch failed ({label})", file=sys.stderr)
        return e.status
    except (ValueError, RecursionError):
        print("invalid", file=sys.stderr)
        return 1
    except OSError as e:
        print(f"error: {e}", file=sys.stderr)
        return 5
    if generate_proofs:
        output = b"".join((p if v == "accepted" else b"null") + b"\n"
                          for p, v in zip(proofs, verdicts))
        if len(output) > MAX_FILE:
            print("batch failed (exhausted)", file=sys.stderr)
            return 3
        sys.stdout.buffer.write(output)
    print(*verdicts, sep="\n", file=sys.stderr if generate_proofs else sys.stdout)
    return int(any(v != "accepted" for v in verdicts))
