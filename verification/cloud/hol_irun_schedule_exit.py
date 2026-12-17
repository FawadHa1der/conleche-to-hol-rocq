"""Use the frozen waitpid monitor for the separate HOL relation driver."""
import hashlib
import importlib.util
from pathlib import Path
import sys

MONITOR = 'verification/cloud/hol_irun_schedule_exit.py'
DRIVER = 'verification/cloud/hol_knot_irun_schedule.py'
BASE_HASH = '50fc6a44d9320d6ffb869c279a80c1964ae9cbba04d44298c992f2bf7de54aa1'


def _load():
    """Keep all earlier start records reproducible by driver_exit.py."""
    path = Path(__file__).resolve().with_name('driver_exit.py')
    if path.resolve(strict=True) != path or hashlib.sha256(path.read_bytes()).hexdigest() != BASE_HASH:
        raise ValueError('unexpected monitor source')
    spec = importlib.util.spec_from_file_location('_irun_monitor', path)
    monitor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(monitor)
    monitor.MONITOR = MONITOR
    monitor.RESULT = {DRIVER: 'knot-result.json'}
    return monitor


def _execution(argv):
    monitor = _load()
    monitor.need(len(argv) >= 5 and argv[3] == DRIVER and argv.count('--execute') == 1,
                 'expected HOL scheduled relation execution')
    return monitor


def verify(argv):
    return _execution(argv).verify(argv)


if __name__ == '__main__':
    argv = sys.orig_argv[:3] + sys.argv[1:]
    base = _execution(argv)
    base.need(sys.orig_argv[:4] == [sys.executable, '-B', '-u', MONITOR], 'wrong monitor command')
    sys.exit(base.run(argv))
