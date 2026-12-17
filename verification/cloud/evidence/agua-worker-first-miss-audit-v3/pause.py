"""Record the active launch, driver and coqchk identities, then request the user pause.

This historical one-shot helper requires the exact three live processes, a
matching start record and launch, and an open original attempt. Never replay it.
"""
from pathlib import Path
from datetime import datetime, timezone
import hashlib
import json
import os
import shlex
import signal
import sys

here = Path(__file__).resolve().parent
root = Path("/workspace/.proof-native") / here.name
attempt = root / "evidence" / "20261217T213239-2b80603d35bb4777988d7bdca9219a8f"
monitor, driver, checker = 780740, 780743, 780989
ticks = {monitor: 18321591, driver: 18321595, checker: 18328370}


def require(ok, name):
    if not ok:
        raise ValueError(name)


def get(path, sha):
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == sha, path)
    return json.loads(raw)


def capture(pid, argv, parent, group):
    p = Path("/proc") / str(pid)
    fields = (p / "stat").read_text().rsplit(") ", 1)[1].split()
    require(int(fields[19]) == ticks[pid] and fields[0] in ("S", "R", "D")
            and int(fields[1]) == parent and int(fields[2]) == group, pid)
    cmd = (p / "cmdline").read_bytes()
    require(cmd == b"".join(os.fsencode(a) + b"\x00" for a in argv), pid)
    return dict(pid=pid, parent=parent, group=group, start_ticks=ticks[pid],
                cmdline_sha256=hashlib.sha256(cmd).hexdigest())


if __name__ == "__main__":
    require(sys.argv[1:] == ["--user-pause"], "explicit pause required")
    fd = os.pidfd_open(checker)
    start = get(here / "driver-start.json", "e11a729db3ddf58a6204e1f63c3ebb4a934b380cf7f8e10e6ff87d9593a7ab68")
    launch = get(here / "launch-tool-return.json", "9d8d188c28f4934e9b4800f9da5234787de43f2d3cad76d156ccfe8cf2ecc99f")
    request = get(attempt / "request.json", "4cbf1fc59c69b5f0443c05b871c64d1133366fdc1b3678c407aaeea895082982")
    require(start["monitor_pid"] == monitor and start["driver_pid"] == driver
            and launch["result"]["session_id"] == 6919, "start")
    with (attempt / "samples.jsonl").open("rb") as stream:
        first, = json.loads(stream.readline())["members"]
    require(first["pid"] == first["pgrp"] == checker and first["ppid"] == driver
            and first["start_ticks"] == ticks[checker], "first sample")
    cmd = shlex.split(launch["arguments"]["cmd"])
    require(cmd[0] == "exec" and cmd[1:4] + cmd[5:] == start["argv"], "launcher")
    matches = [capture(monitor, cmd[1:], 1, 780739),
               capture(driver, start["argv"], monitor, 780739),
               capture(checker, request["command"], driver, checker)]
    require(not (attempt / "receipt.json").exists() and not (here / "driver-exit.json").exists(),
            "already completed")
    print(json.dumps(dict(observed_utc=datetime.now(timezone.utc).isoformat(),
                          processes=matches, intent="user pause", full_port_complete=False,
                          proof_acceptance=False, recursive_kernel_checked=False)), flush=True)
    signal.pidfd_send_signal(fd, signal.SIGTERM)
    print("Requested SIGTERM only for the pinned checker via pidfd", flush=True)
