"""Ask Linux to release clean file pages of completed project workloads.

No file contents or limits are changed. Use only between proof, storage
and Git jobs. The ordinary admission checks still observe actual usage.
"""
import argparse
import fcntl
import json
import os
from pathlib import Path
import stat

from linux_job import DEFAULT_LOCK, memory_sample

ROOT = Path('/workspace/conleche-to-hol-rocq')
NATIVE = ROOT.parent / '.proof-native'
TREES = (ROOT/'verification', ROOT/'.git/objects', NATIVE)
USAGE = Path('/sys/fs/cgroup/memory.current')


def advise(path, uid):
    if path.resolve(strict=True) != path or not path.is_dir():
        raise ValueError('unexpected root')
    files = total = 0
    before = int(USAGE.read_bytes())
    def fail(error):
        raise error

    for _, _, names, fd in os.fwalk(path, follow_symlinks=False, onerror=fail):
        for leaf in names:
            ino = os.stat(leaf, dir_fd=fd, follow_symlinks=False)
            if ino.st_uid != uid or not stat.S_ISREG(ino.st_mode) or not ino.st_size:
                continue
            src = os.open(leaf, os.O_NOFOLLOW | os.O_RDONLY | os.O_NONBLOCK, dir_fd=fd)
            try:
                current = os.fstat(src)
                if current != ino:
                    raise ValueError('file changed before read advice')
                os.posix_fadvise(src, 0, 0, os.POSIX_FADV_DONTNEED)
                if os.fstat(src) != current:
                    raise ValueError('file changed during read advice')
                total += ino.st_size
                files += 1
            finally:
                os.close(src)
    return dict(path=str(path), before=before, after=int(USAGE.read_bytes()),
                files=files, bytes=total)


def run(native=False):
    if Path.cwd() != ROOT:
        raise ValueError('wrong repository')
    with DEFAULT_LOCK.open('rb') as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        fd = os.open(NATIVE, os.O_RDONLY | os.O_NOFOLLOW | os.O_DIRECTORY)
        try:
            fcntl.flock(fd, fcntl.LOCK_EX | fcntl.LOCK_NB)
            roots = TREES if native else TREES[:2]
            work = [advise(p, os.getuid()) for p in roots]
            return dict(action='POSIX_FADV_DONTNEED', trees=work, memory=memory_sample(),
                        proof_acceptance=False, full_port_complete=False)
        finally:
            os.close(fd)


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    cli.add_argument('--include-native', action='store_true', help='also advise the idle proof builds')
    print(json.dumps(run(cli.parse_args().include_native), indent=2))
