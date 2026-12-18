"""Verify the pinned W3C corpora before passing local fixtures to each suite."""

import argparse
import hashlib
import io
import tarfile
import tempfile
from pathlib import Path
from urllib.request import urlopen

import rdf
import rules
import shacl
import sparql


SNAPSHOTS = {
    "rdf-tests": (
        "ab6f47a1c81b1259d579233ec8be4afd35842e33",
        "d03ba4e894e101cd1a3a42eeea5ef2b52ac690938ce99d8555ce0c45a66b54b2",
    ),
    "data-shapes": (
        "33b7720f7d44fcd5a904b41e353983fbbdfee94e",
        "c538aa367d52351be78b6556be1bb2911db5c88177ed6b6336d8b6e008ce5aa2",
    ),
}


def unpack(name: str, cache: Path, dest: Path) -> Path:
    revision, expected = SNAPSHOTS[name]
    path = cache / f"{name}-{revision}.tar.gz"
    if path.exists():
        data = path.read_bytes()
    else:
        url = f"https://codeload.github.com/w3c/{name}/tar.gz/{revision}"
        with urlopen(url, timeout=90) as response:
            data = response.read()
    if hashlib.sha256(data).hexdigest() != expected:
        raise ValueError(f"wrong W3C archive digest for {path}")
    if not path.exists():
        path.write_bytes(data)
    with tarfile.open(fileobj=io.BytesIO(data)) as archive:
        archive.extractall(dest, filter="data")
    return dest / f"{name}-{revision}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", type=Path, required=True)
    parser.add_argument("--cache", type=Path, default=Path("target/standards"))
    args = parser.parse_args()
    binary = args.binary.resolve(strict=True)
    args.cache.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as directory:
        fixtures = unpack("rdf-tests", args.cache, Path(directory))
        shapes = unpack("data-shapes", args.cache, Path(directory))
        rdf.check(binary, fixtures)
        rules.check(binary, fixtures)
        sparql.check(binary, fixtures)
        shacl.check(binary, shapes)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("run without -O to enable all test assertions")
    main()
