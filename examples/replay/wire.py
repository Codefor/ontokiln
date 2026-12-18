"""JSON admission and verifier selection shared by both replay modes."""
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
MAX_BYTES = 65_536


def unique(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise ValueError("duplicate key")
    return obj


def reject_number(_):
    raise ValueError("only integer references are supported")


def decode(data):
    return json.loads(data.decode("utf-8"), object_pairs_hook=unique,
                      parse_float=reject_number, parse_constant=reject_number)


def command(args):
    if args.native:
        return [ROOT / ".lake" / "build" / "bin" / "ontokiln-replay"]
    prefix = [] if args.direct else ["lake", "env"]
    return [*prefix, "lean", "--run", "examples/Replay.lean"]
