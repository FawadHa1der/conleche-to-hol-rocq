#!/usr/bin/env python3
"""Advise eviction of this task's unused native-tool read cache, without writes.

Never use this while a native/Lean job uses these distributions. This is not
system drop_caches, a memory reservation, or permission to credit possible reclaim.
"""
import argparse
import datetime
import hashlib
import json
import os
from pathlib import Path
import stat
import time


def observation():
    root = Path("/sys/fs/cgroup")
    return {"recorded_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
            "memory_current": int((root / "memory.current").read_text()),
            "memory_events": dict(line.split() for line in (root / "memory.events").read_text().splitlines())}


def signature(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_size,
            value.st_mtime_ns, value.st_ctime_ns)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-root", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    root = args.native_root.absolute()
    if root.is_symlink() or root.resolve() != root:
        raise RuntimeError("Native root has a symlinked parent")
    directories = [root / "lean/lean-4.35.0-linux", root / "lean/lean-4.37.0-nightly-2026-10-20-linux"]
    archives = [root / "downloads/lean-4.35.0-linux.tar.zst",
                root / "downloads/lean-4.37.0-nightly-2026-10-20-linux.tar.zst"]
    paths = []
    for directory in directories:
        if directory.is_symlink() or not directory.is_dir() or directory.resolve() != directory:
            raise RuntimeError("Unsafe/missing native distribution root")
        for current, subdirectories, files in os.walk(directory, followlinks=False):
            subdirectories[:] = [name for name in subdirectories if not (Path(current) / name).is_symlink()]
            for name in files:
                path = Path(current) / name
                if stat.S_ISREG(path.lstat().st_mode):
                    paths.append(path)
    for path in archives:
        if path.resolve() != path or not stat.S_ISREG(path.lstat().st_mode):
            raise RuntimeError("Unsafe/missing verified archive path")
        paths.append(path)
    receipt = {"full_port_complete": False, "action": "POSIX_FADV_DONTNEED on task-owned native-tool regular files only",
               "content_reads": False, "content_writes": False, "sync_or_system_drop_caches": False,
               "potential_reclaim_counted_for_admission": False, "before": observation(),
               "files_advised": 0, "logical_bytes_advised": 0, "errors": []}
    metadata = hashlib.sha256()
    started = time.monotonic()
    try:
        for path in sorted(paths):
            path.resolve().relative_to(root)
            expected = signature(path.lstat())
            descriptor = os.open(path, os.O_RDONLY | os.O_NOFOLLOW | os.O_CLOEXEC)
            try:
                actual = signature(os.fstat(descriptor))
                if actual != expected or not stat.S_ISREG(actual[2]):
                    raise RuntimeError("File identity changed before advisory operation")
                metadata.update(json.dumps([str(path.relative_to(root)), actual]).encode() + b"\n")
                try:
                    os.posix_fadvise(descriptor, 0, 0, os.POSIX_FADV_DONTNEED)
                except OSError as error:
                    receipt["errors"].append({"path": str(path), "error": str(error)})
                else:
                    receipt["files_advised"] += 1
                    receipt["logical_bytes_advised"] += actual[3]
                if signature(os.fstat(descriptor)) != actual or signature(path.lstat()) != actual:
                    raise RuntimeError("File metadata changed during advisory operation")
            finally:
                os.close(descriptor)
        receipt["metadata_before_after_equal"] = True
        receipt["metadata_inventory_sha256"] = metadata.hexdigest()
        receipt["status"] = "completed" if not receipt["errors"] else "completed_with_advisory_errors"
    except BaseException as error:
        receipt["status"] = "failed"
        receipt["error"] = type(error).__name__ + ": " + str(error)
        raise
    finally:
        receipt["elapsed_seconds"] = time.monotonic() - started
        receipt["after"] = observation()
        receipt["observed_memory_current_change"] = receipt["after"]["memory_current"] - receipt["before"]["memory_current"]
        receipt["measurement_caveat"] = "Other jobs may allocate/free concurrently; observed change is not attributed solely to this advisory operation."
        with args.receipt.open("x") as out:
            json.dump(receipt, out, indent=2)
            out.write("\n")
        print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
