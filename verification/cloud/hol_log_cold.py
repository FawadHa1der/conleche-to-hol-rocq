"""Retire only pinned superseded failed HOL command logs. Linux, Python 3.10+.

From the repository root, first save the plan somewhere durable outside the builds.
    python3 -B verification/cloud/hol_log_cold.py plan > new-plan.json
    sha256sum new-plan.json
    python3 -B verification/cloud/hol_log_cold.py retire new-plan.json --sha256 DIGEST
    python3 -B verification/cloud/hol_log_cold.py retire new-plan.json --sha256 DIGEST --apply
    python3 -B verification/cloud/hol_log_cold.py restore new-plan.json --sha256 DIGEST --apply

Pin the plan and its digest in the evidence history before retiring anything.
A partial run is resumable with the same plan. Keep the build directories
quiescent throughout. An advisory lock serializes this tool only. Restore before
re-running historical evidence checks. No proof is accepted by this program.
"""

import argparse
from contextlib import ExitStack, contextmanager
import fcntl
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import tarfile
from typing import NamedTuple


class Pin(NamedTuple):
    archive: str
    receipt: str
    log: str


# Immutable archive sidecars, prior failed reviews, and failed receipt hashes.
PINS = {
    "hol-rows-111-166-v7": Pin(
        "8f240672721ea707f956e069f3bc5f02823054c8df87e22d94836717bbb73ad9",
        "f2ff600b76cb96ee4b9ff63a1c17a69011b5fd56196c36c3d0b8dd31d45b86b4",
        "3a5f87e8cd2421487d0df9f9175964cd26417e36e000bf430ff5f14b017ced53"),
    "hol-rows-111-166-v6": Pin(
        "4bf2bb69013cb6a8df61652eb5ffe40e35bdfae14ac533fdd0dab95aa016957a",
        "a218c8797ba55f1e26e501d2ef1357918bf459b9ed024d17397455239b4b7fcc",
        "54df5edcf06460e96bb44f983333db4d0e567a125b0d7559e32c368cfa0ab034"),
    "hol-rows-111-166-v5": Pin(
        "5268728c962768494df1a84173857dce23a011148a69414465f9dba185db3837",
        "ce13cca8b9c9607e524f19d9680ae54cfdcad8637fe6a07c70a0eb40694bd914",
        "56190308804194af0c27f866c1cc2ab989ecb307d38d86dc6bf192f2e01fada8"),
    "hol-rows-111-166-v4": Pin(
        "136448456e4453c2e4b971576cf3df38a42dbbafc70836ff929789f49a7aded9",
        "464865d029b6c31dae23c343baac8ef2c2423f1a4935a3005c6732b54221dd4b",
        "4468b3432355ffbb773d636cc8f3e6456c1d55c6fb343ee329cbfbab764acdfd"),
    "hol-linux-knot-65-110-v5": Pin(
        "4adb2fb0be4fa8e393d7104d9e355810ba998aa97a64d6c009e110130a557a6f",
        "2328369dec2bd47cdfef153d649925b0b6ff15ee4822b376f84f0ea4a7fc772c",
        "9cb82f3642f06754e942186339f3a7efd4d4105c378fdeba8bdbaacf817253a1"),
    "hol-linux-knot-65-110-v6": Pin(
        "11a7f56e3fb0622788ef58e01f74e6109763ce0c6930663b389f475312112631",
        "724202b531342274bbbd037c91385d9770cd211c58e189e72a3f5f0c46f4318e",
        "b6805bde1fdb20fc57d0f584f79ae9cb915e8fbfca5b44e0b229f7c3116d07b6"),
    "hol-linux-knot-65-110-v7": Pin(
        "13c6cf729949bb36b8241cd97510fa6ec58264b619745927fb46f83ac2f46975",
        "87f07e16dd1eaf05872aa3beb6d42cb3c42a6274ceb0be6007008cb0cc1cf1e0",
        "339b0a25ec6963b47494986e3a5f8896625220d378148f09e23089ea0c68fd18"),
    "hol-linux-knot-65-110-v8": Pin(
        "619eb1c8ec8771372e15fc958c2ee188e968d578cac90dee19b33c7e8f83d813",
        "46560ff12988d3b5cac060aca921401ace9852c24930368401d8aaa658ac56ec",
        "773cdcf7be29ddaed0a6d04db1861f971421bb371f4e0fe84b009f359f2c0e63"),
    "hol-linux-knot-111-166-v2": Pin(
        "b0089daf75a1cbd6cb25551409649cbf88121dd0bd3fdffe76fc8b147b59ca61",
        "1f04b6c0e68f115e92a9f06e0fcd12623d4b56286fd4b961f0d183e4e5bb706b",
        "35b948fa86a0a53f61c8567eec5b38a4a5f95dea17cdcbbc957efa2fdb063c3c"),
    "hol-rows-111-166-v2": Pin(
        "3b7777c3692c409c64c17ddd6628421e67223612b70a1307d6b2c7dce07ed4af",
        "cc42dbce23fea3703fb2cdbf81af5b24973780b9829db0a9634832d32c2da9cd",
        "609754aa046062d131c3bd43ade03d0975f73818c5864925a8ec246344a53d95"),
    "hol-rows-111-166-v3": Pin(
        "193b56871a50001386e4cde44d1c7a4d24905a57fc6771e4a9a26af87577d3fc",
        "1fb6e69f81d45dd0e950dcca30248b3a55f2e3e3c3c19dbd21f391726f42730b",
        "613c66a46c85196c1afc775a2a0b7047f0eb04aeb7c0656abdc7395860538061"),
}
EVIDENCE = Path("verification/cloud/evidence")
INCOMPLETE = dict(full_port_complete=False, proof_acceptance=False)
BLOCK = 1 << 20
LOG = "command.log"


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def canonical(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()


def digest(data):
    return hashlib.sha256(data).hexdigest()


def stream_sha(stream):
    h = hashlib.sha256()
    for block in iter(lambda: stream.read(BLOCK), b""):
        h.update(block)
    return h.hexdigest()


@contextmanager
def directory(path):
    require(path.is_absolute() and ".." not in path.parts, f"unsafe path: {path}")
    with ExitStack() as stack:
        fd = None
        for part in path.parts:
            fd = os.open(part, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW, dir_fd=fd)
            stack.callback(os.close, fd)
        yield fd


def signature(s):
    return (s.st_dev, s.st_ino, s.st_nlink, s.st_mode, s.st_size, s.st_mtime_ns, s.st_ctime_ns)


class Inputs:
    """Hold open exactly the inodes compared in preflight, including attempt dirs."""
    def __init__(self, stack):
        self.stack, self.files = stack, []

    def open(self, path, *, optional_log=False):
        parent = self.stack.enter_context(directory(path.parent))
        flags = os.O_RDONLY | os.O_NONBLOCK | os.O_NOFOLLOW
        if optional_log:
            flags |= os.O_NOATIME
        try:
            fd = os.open(path.name, flags, dir_fd=parent)
        except FileNotFoundError:
            if optional_log:
                return parent, None
            raise
        stream = self.stack.enter_context(os.fdopen(fd, "rb"))
        s = os.fstat(fd)
        require(stat.S_ISREG(s.st_mode) and s.st_nlink == 1, f"linked or special: {path}")
        self.files.append((path, parent, stream, signature(s)))
        return parent, stream

    def read(self, path):
        data = self.open(path)[1].read(16 * BLOCK + 1)
        require(len(data) <= 16 * BLOCK, f"oversized JSON or checksum: {path}")
        return data

    def recheck(self):
        for path, parent, stream, sig in self.files:
            with directory(path.parent) as fresh:
                require(os.path.samestat(os.fstat(parent), os.fstat(fresh)), f"moved parent: {path}")
            current = os.stat(path.name, dir_fd=parent, follow_symlinks=False)
            require(signature(current) == sig == signature(os.fstat(stream.fileno())),
                    f"changed during verification: {path}")


def git_bytes(repo, rel, expected):
    # Raw Git blob, without a checkout, filters, replacement refs or a network fetch.
    cmd = ["git", "--no-replace-objects", "cat-file", "blob", f"HEAD:{rel}"]
    with subprocess.Popen(cmd, cwd=repo, stdout=subprocess.PIPE,
                          env={"PATH": "/usr/bin:/bin", "GIT_NO_LAZY_FETCH": "1",
                               "GIT_TERMINAL_PROMPT": "0"}) as p:
        actual = stream_sha(p.stdout)
        require(p.wait() == 0 and actual == expected, f"missing or changed Git blob: {rel}")


def verify_failure(name, build, review, result, receipt, pin):
    for obj, expected in ((result, "incomplete"), (review, "command_failed"),
                          (receipt, "command_failed")):
        require(obj["status"] == expected and all(obj[k] is False for k in INCOMPLETE),
                f"wrong failure status: {name}")
    rows = result["commands"]
    last = rows[-1]
    require(last["label"] == "ocamlrun" and last["cwd"] == str(build)
            and last["status"] == "command_failed" and last["receipt_sha256"] == pin.receipt
            and all(r["status"] == "command_passed_not_proof_accepted" for r in rows[:-1]),
            f"wrong terminal failure: {name}")
    require(receipt["cwd"] == str(build) and receipt["command"] == last["command"]
            and receipt["exit_code"] == review["exit_code"] != 0
            and receipt["evidence_files"][LOG] == pin.log, f"wrong receipt: {name}")
    bounds = (65, 110) if "65-110" in name else (111, 166)
    require((result["first"], result["last"]) == bounds, f"wrong range: {name}")
    if name == "hol-linux-knot-111-166-v2":
        # This one older diagnosis names the final command and uses receipt_sha256.
        require(review["failed"] == "ocamlrun" and review["receipt_sha256"] == pin.receipt
                and review["commands"] == len(rows), "legacy diagnosis mismatch")
    else:
        require(review["last_receipt_sha256"] == pin.receipt
                and review["command_receipts_verified"] == len(rows)
                and (review["first"], review["last"]) == bounds, f"wrong review: {name}")
    if "log_sha256" in review:
        require(review["log_sha256"] == pin.log, f"wrong reviewed log: {name}")


def inspect_archive(archive, build, attempt, pin, result_sha, live, out=None):
    """Read pinned bytes only. Never pass an archive path to a filesystem operation."""
    selected = {
        "knot-result.json": result_sha,
        f"evidence/{attempt}/receipt.json": pin.receipt,
        f"evidence/{attempt}/{LOG}": pin.log,
    }
    # Archives may have been created from the build, its parent or /workspace.
    roots = ("", build.name + "/", f".proof-native/{build.name}/",
             str(build).lstrip("/") + "/")
    seen, matched = set(), set()
    archive.seek(0)
    with gzip.GzipFile(fileobj=archive) as gz, tarfile.open(fileobj=gz, mode="r|") as tar:
        for m in tar:
            path = m.name.removeprefix("./")
            if path in (".", "") and m.isdir():
                continue
            require(not path.startswith("/") and not set(path.split("/")) & {"", "..", "."}
                    and path not in seen and (m.isdir() or m.type in (tarfile.REGTYPE, tarfile.AREGTYPE))
                    and not m.issparse(), f"unsafe or duplicate archive entry: {m.name}")
            seen.add(path)
            for prefix in roots:
                key = path.removeprefix(prefix)
                if not path.startswith(prefix) or key not in selected:
                    continue
                require(key not in matched and m.isfile(), f"ambiguous archived evidence: {path}")
                matched.add(key)
                h = hashlib.sha256()
                is_log = key.endswith("/" + LOG)
                with tar.extractfile(m) as data:
                    for chunk in iter(lambda: data.read(BLOCK), b""):
                        h.update(chunk)
                        if is_log and live is not None:
                            require(live.read(len(chunk)) == chunk, f"unequal live bytes: {path}")
                        if is_log and out is not None:
                            out.write(chunk)
                require(h.hexdigest() == selected[key], f"wrong member hash: {path}")
                if is_log:
                    require(live is None or not live.read(1), f"extra live bytes: {path}")
                    log = dict(member=m.name, size=m.size)
                break
        # Require the gzip trailer to authenticate too.
        while gz.read(BLOCK):
            pass
    require(matched == set(selected), f"missing members in {build.name}")
    return log


def metadata(live):
    s = os.fstat(live.fileno())
    return dict(mode=stat.S_IMODE(s.st_mode), atime_ns=s.st_atime_ns, mtime_ns=s.st_mtime_ns)


def stage(files, repo, native, name, prior=None):
    pin, build = PINS[name], native / name
    evidence = EVIDENCE / name
    review_file = "failed-review.json" if "65-110" in name else "diagnosis.json"
    review = files.read(repo / evidence / review_file)
    sidecar = files.read(repo / evidence / "build.tar.gz.sha256")
    rel = evidence / "build.tar.gz"
    require(sidecar == f"{pin.archive}  {rel}\n".encode(), f"wrong sidecar: {name}")
    archive = files.open(repo / rel)[1]
    require(stream_sha(archive) == pin.archive, f"wrong archive: {name}")
    git_bytes(repo, rel, pin.archive)
    git_bytes(repo, evidence / review_file, digest(review))
    git_bytes(repo, evidence / "build.tar.gz.sha256", digest(sidecar))
    result_raw = files.read(build / "knot-result.json")
    result = json.loads(result_raw)
    recorded = result["commands"][-1]["attempt"]
    attempt = Path(recorded).name
    folder = build / "evidence" / attempt
    require(re.fullmatch(r"[0-9]{8}T[0-9]{6}-[0-9a-f]{32}", attempt)
            and str(folder) == recorded, f"unexpected attempt: {name}")
    receipt = files.read(folder / "receipt.json")
    require(digest(receipt) == pin.receipt, f"wrong final receipt: {name}")
    verify_failure(name, build, json.loads(review), result, json.loads(receipt), pin)
    parent, live = files.open(folder / LOG, optional_log=True)
    require(live is not None or prior is not None, f"cannot plan missing log: {name}")
    attrs = metadata(live) if live is not None else prior["metadata"]
    require(set(attrs) == {"mode", "atime_ns", "mtime_ns"}
            and all(type(n) is int and 0 <= n < 2**63 for n in attrs.values())
            and 0 < attrs["mode"] <= 0o777, f"invalid metadata: {name}")
    if prior is not None:
        # A read by a separate historical checker may have advanced atime.
        attrs["atime_ns"] = prior["metadata"]["atime_ns"]
    require(type(attrs["atime_ns"]) is int and 0 <= attrs["atime_ns"] < 2**63,
            "invalid atime")
    if live is not None:
        fcntl.flock(live, fcntl.LOCK_EX | fcntl.LOCK_NB)
    args = archive, build, attempt, pin, digest(result_raw)
    data = inspect_archive(*args, live)
    entry = dict(name=name, attempt=attempt, metadata=attrs, archive_sha256=pin.archive,
                 review_sha256=digest(review), receipt_sha256=pin.receipt,
                 log_sha256=pin.log, result_sha256=digest(result_raw), **data)
    return entry, parent, live, args


def restore(entry, parent, args, inputs):
    # Unnamed files vanish on interruption, and linkat can never replace a file.
    fd = os.open(".", os.O_RDWR | os.O_TMPFILE, 0o600, dir_fd=parent)
    with os.fdopen(fd, "w+b") as out:
        inspect_archive(*args, None, out)
        out.seek(0)
        require(stream_sha(out) == entry["log_sha256"], "restore readback failed")
        attrs = entry["metadata"]
        os.fchmod(fd, attrs["mode"])
        os.utime(fd, ns=(attrs["atime_ns"], attrs["mtime_ns"]))
        os.fsync(fd)
        require(metadata(out) == attrs, "metadata restore failed")
        inputs.recheck()
        os.link(f"/proc/self/fd/{fd}", LOG, dst_dir_fd=parent, follow_symlinks=True)
        os.fsync(parent)


def execute(repo, native, action, *, names=(), manifest=None, sha256=None, apply=False):
    require(action in ("plan", "verify", "retire", "restore")
            and (not apply or action in ("retire", "restore")), "bad action")
    with ExitStack() as stack:
        lock = stack.enter_context(directory(native))
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        plan_files = Inputs(stack)
        if action == "plan":
            names = list(names or PINS)
            prior = [None] * len(names)
        else:
            require(manifest is not None and all(not manifest.is_relative_to(native / n)
                                                 for n in PINS), "plan inside a build")
            raw = plan_files.read(manifest)
            require(digest(raw) == sha256, "manifest digest mismatch")
            prior = json.loads(raw)["builds"]
            names = [r["name"] for r in prior]
        require(names and len(set(names)) == len(names) and set(names) <= PINS.keys(),
                "unexpected, duplicate or empty build list")
        work = []
        for name, previous in zip(names, prior):
            inputs = Inputs(stack)
            entry, parent, live, args = stage(inputs, repo, native, name, previous)
            work.append((entry, inputs, parent, live, args))
        plan = dict(schema=1, builds=[w[0] for w in work], **INCOMPLETE)
        if action != "plan":
            require(canonical(plan) == raw, "manifest differs from verified evidence")
        plan_files.recheck()
        for _, inputs, _, _, _ in work:
            inputs.recheck()
        if action == "plan":
            return plan
        report = []
        for entry, inputs, parent, live, args in work:
            change = (action == "retire" and live is not None
                      or action == "restore" and live is None)
            if change and apply:
                plan_files.recheck()
                inputs.recheck()
                if action == "retire":
                    os.unlink(LOG, dir_fd=parent)
                    os.fsync(parent)
                else:
                    restore(entry, parent, args, inputs)
            report.append(dict(name=entry["name"], initially_present=live is not None,
                               change=change, size=entry["size"]))
        return dict(action=action, applied=apply, manifest_sha256=sha256, builds=report,
                    change_bytes=sum(item["size"] for item in report if item["change"]),
                    **INCOMPLETE)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(required=True, dest="action")
    actions.add_parser("plan").add_argument("names", nargs="*", metavar="BUILD")
    for op in ("verify", "retire", "restore"):
        p = actions.add_parser(op)
        p.add_argument("manifest", type=lambda s: Path(s).absolute())
        p.add_argument("--sha256", required=True)
        if op != "verify":
            p.add_argument("--apply", action="store_true")
    result = execute(Path(__file__).absolute().parents[2], Path("/workspace/.proof-native"),
                     **vars(parser.parse_args()))
    sys.stdout.buffer.write(canonical(result))


if __name__ == "__main__":
    main()
