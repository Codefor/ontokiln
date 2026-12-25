#!/usr/bin/env python3
"""Run one OntoKiln CLI operation with Linux process limits and staged output."""

import argparse
from contextlib import ExitStack
import json
import os
from pathlib import Path
import resource
import selectors
import shutil
import signal
import subprocess
import sys
import tempfile
import time

CHUNK = 64 * 1024
DIAGNOSTIC_LIMIT = 1024 * 1024


def positive(value):
    number = int(value)
    if not 0 < number <= sys.maxsize:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return number


def build_destination(command):
    indices = [i for i, arg in enumerate(command) if arg == "--pack" or arg.startswith("--pack=")]
    if len(indices) != 1:
        raise ValueError("build requires exactly one --pack destination")
    i = indices[0]
    if command[i] == "--pack":
        if i + 1 >= len(command) or command[i + 1].startswith("-"):
            raise ValueError("missing --pack destination")
        return slice(i, i + 2), command[i + 1]
    return slice(i, i + 1), command[i].partition("=")[2]


def set_address_limit(maximum):
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    maximum = min([maximum] + [limit for limit in (soft, hard) if limit != resource.RLIM_INFINITY])
    resource.setrlimit(resource.RLIMIT_AS, (maximum, maximum))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))


def publish_pack(staged_pack, destination, report):
    # The engine has already synced the Pack. Persist the outer rename as well.
    parent = os.open(destination.parent, os.O_RDONLY | os.O_DIRECTORY)
    try:
        os.replace(staged_pack, destination)
        report["pack_replaced"] = True
        try:
            os.fsync(parent)
        except OSError as error:
            report.update(status="rejected", reason="publication_sync_failed", message=str(error))
    finally:
        os.close(parent)


def supervise(binary, command, options, stdout, stderr):
    started = time.monotonic()
    deadline = started + options.timeout_ms / 1000
    reason = None
    output_bytes = 0
    diagnostic_bytes = 0
    cancelled_at = None
    stopped_at = None

    def cancel(_signum, _frame):
        nonlocal cancelled_at
        if cancelled_at is None:
            cancelled_at = time.monotonic()

    with ExitStack() as stack:
        for sig in (signal.SIGINT, signal.SIGTERM):
            previous = signal.signal(sig, cancel)
            stack.callback(signal.signal, sig, previous)
        child = stack.enter_context(subprocess.Popen(
            [binary, *command], stdin=subprocess.DEVNULL,
            stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True,
            preexec_fn=lambda: set_address_limit(options.max_address_space_bytes),
        ))
        selector = stack.enter_context(selectors.DefaultSelector())
        selector.register(child.stdout, selectors.EVENT_READ, "output")
        selector.register(child.stderr, selectors.EVENT_READ, "diagnostic")
        status = usage = None

        def stop():
            nonlocal stopped_at
            if stopped_at is not None:
                return
            stopped_at = time.monotonic()
            # The unreaped child still owns its PID and process group ID.
            try:
                os.killpg(child.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass

        try:
            while status is None or selector.get_map():
                remaining = deadline - time.monotonic()
                if reason is None:
                    if cancelled_at is not None:
                        reason = "cancelled"
                    elif remaining <= 0:
                        reason = "deadline"
                    if reason is not None and status is None:
                        stop()
                if status is None:
                    pid, wait_status, measured = os.wait4(child.pid, os.WNOHANG)
                    if pid:
                        status, usage = os.waitstatus_to_exitcode(wait_status), measured
                        child.returncode = status
                        reaped_at = time.monotonic()
                if reason is not None and status is not None:
                    break
                delay = min(0.01, max(remaining, 0))
                ready = selector.select(delay)
                if not ready and not selector.get_map():
                    if status is None and delay:
                        time.sleep(delay)
                    continue
                for key, _ in ready:
                    data = os.read(key.fd, CHUNK)
                    if not data:
                        selector.unregister(key.fileobj)
                    elif key.data == "output":
                        if reason is None and output_bytes + len(data) > options.max_output_bytes:
                            reason = "output_bytes"
                            if status is None:
                                stop()
                        if reason is None:
                            stdout.write(data)
                            output_bytes += len(data)
                    elif diagnostic_bytes < DIAGNOSTIC_LIMIT:
                        kept = data[:DIAGNOSTIC_LIMIT - diagnostic_bytes]
                        stderr.write(kept)
                        diagnostic_bytes += len(kept)
            if reason is None and cancelled_at is not None:
                reason = "cancelled"
        finally:
            if status is None:
                stop()
                _, wait_status, _ = os.wait4(child.pid, 0)
                child.returncode = os.waitstatus_to_exitcode(wait_status)

    # Linux wait4 reports this process's maximum resident set in KiB.
    peak_rss_bytes = usage.ru_maxrss * 1024
    if reason is None:
        if status:
            reason = "child_failed"
        elif options.max_rss_bytes is not None and peak_rss_bytes > options.max_rss_bytes:
            reason = "rss_bytes"
    return {
        "status": "rejected" if reason else "complete",
        "reason": reason,
        "child_exit": status,
        "peak_rss_bytes": peak_rss_bytes,
        "staged_output_bytes": output_bytes,
        "output_bytes": 0,
        "child_wall_ms": (reaped_at - started) * 1000,
        "stop_to_reap_ms": (reaped_at - stopped_at) * 1000 if stopped_at is not None else None,
        "cancel_to_reap_ms": (reaped_at - cancelled_at) * 1000
        if cancelled_at is not None and cancelled_at <= reaped_at else None,
    }


def run(options):
    command = list(options.engine_args)
    if command and command[0] == "--":
        command.pop(0)
    if not command or command[0] not in ("query", "validate", "build"):
        raise ValueError("expected query, validate or build after --")
    if command[0] == "query" and "--allow-truncation" in command:
        raise ValueError("process-budgeted queries require complete output")
    with ExitStack() as stack:
        staged_pack = None
        if command[0] == "build":
            slot, original = build_destination(command)
            destination = Path(original)
            if not destination.name:
                raise ValueError("missing --pack destination")
            destination.parent.mkdir(parents=True, exist_ok=True)
            staging = Path(stack.enter_context(tempfile.TemporaryDirectory(
                prefix=".ontokiln-budget-", dir=destination.parent,
            )))
            staged_pack = staging / "result.pack"
            command[slot] = ["--pack", str(staged_pack)]
        stdout = stack.enter_context(tempfile.TemporaryFile())
        stderr = stack.enter_context(tempfile.TemporaryFile())
        report = supervise(options.binary, command, options, stdout, stderr)
        stderr.seek(0)
        shutil.copyfileobj(stderr, sys.stderr.buffer)
        if report["status"] == "complete":
            stdout.seek(0)
            if staged_pack is not None:
                # Build receipts are bounded by the same output cap. Rewrite only
                # the path exposed to callers before touching the destination.
                receipt = json.load(stdout)
                if receipt.get("fixpoint_reached") is not True or not staged_pack.is_file():
                    raise ValueError("build did not produce a complete Pack")
                receipt["pack"] = original
                payload = (json.dumps(receipt, separators=(",", ":")) + "\n").encode()
                if len(payload) > options.max_output_bytes:
                    report.update(status="rejected", reason="output_bytes")
                else:
                    publish_pack(staged_pack, destination, report)
                    if report["status"] == "complete":
                        sys.stdout.buffer.write(payload)
                        report["output_bytes"] = len(payload)
            else:
                shutil.copyfileobj(stdout, sys.stdout.buffer)
                report["output_bytes"] = report["staged_output_bytes"]
        print(json.dumps({"process_budget": report}), file=sys.stderr)
        return 0 if report["status"] == "complete" else 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary", required=True, type=Path)
    parser.add_argument("--timeout-ms", required=True, type=positive)
    parser.add_argument("--max-address-space-bytes", required=True, type=positive)
    parser.add_argument("--max-output-bytes", required=True, type=positive)
    parser.add_argument("--max-rss-bytes", type=positive,
                        help="Reject delivery above this Linux wait4 high-water mark")
    parser.add_argument("engine_args", nargs=argparse.REMAINDER)
    options = parser.parse_args()
    if not sys.platform.startswith("linux"):
        parser.error("process budget policy requires Linux")
    if options.engine_args and options.engine_args[0] != "--":
        parser.error("separate OntoKiln arguments with --")
    options.binary = options.binary.resolve()
    try:
        return run(options)
    except (OSError, ValueError, subprocess.SubprocessError) as error:
        print(json.dumps({"process_budget": {"status": "rejected", "reason": "adapter_failed",
                                            "message": str(error)}}), file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main())
