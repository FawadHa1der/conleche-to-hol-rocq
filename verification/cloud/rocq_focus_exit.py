"""Use the frozen waitpid monitor for the Rocq single-file diagnostics."""
import hashlib
import importlib.util
from pathlib import Path
import sys

MONITOR = 'verification/cloud/rocq_focus_exit.py'
DRIVER = 'verification/cloud/rocq_focus.py'
BASE_HASH = '50fc6a44d9320d6ffb869c279a80c1964ae9cbba04d44298c992f2bf7de54aa1'


def _load():
    """Keep all earlier start records reproducible by driver_exit.py."""
    path = Path(__file__).resolve().with_name('driver_exit.py')
    if path.resolve(strict=True) != path or hashlib.sha256(path.read_bytes()).hexdigest() != BASE_HASH:
        raise ValueError('unexpected monitor source')
    spec = importlib.util.spec_from_file_location('_focus_monitor', path)
    monitor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(monitor)
    monitor.MONITOR = MONITOR
    monitor.RESULT = {DRIVER: 'focus.json'}
    return monitor


def _execution(argv):
    monitor = _load()
    monitor.need(len(argv) == 12 and argv[3] == DRIVER
                 and argv[4::2] == ['--origin', '--pin', '--name', '--build']
                 and not any(v.startswith('-') for v in argv[5::2]),
                 'expected one Rocq module')
    return monitor


def verify(argv):
    return _execution(argv).verify(argv)


if __name__ == '__main__':
    argv = sys.orig_argv[:3] + sys.argv[1:]
    base = _execution(argv)
    base.need(sys.orig_argv[:4] == [sys.executable, '-B', '-u', MONITOR], 'wrong monitor command')
    sys.exit(base.run(argv))
