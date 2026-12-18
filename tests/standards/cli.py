"""Run a successful public CLI command. Errors and timeouts must fail the suite."""

import json
import subprocess
from pathlib import Path


def run(binary: Path, *args: str | Path) -> dict:
    result = subprocess.run([binary, *args], check=True, stdout=subprocess.PIPE, timeout=30)
    return json.loads(result.stdout)
