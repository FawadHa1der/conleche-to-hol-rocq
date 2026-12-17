"""Use the frozen waitpid monitor for the HOL target replay."""
import hashlib
import importlib.util
from pathlib import Path
import sys
import re

MONITOR = 'verification/cloud/hol_final_schedule_exit.py'
DRIVER = 'verification/cloud/hol_knot_final_schedule.py'
BASE_HASH = '50fc6a44d9320d6ffb869c279a80c1964ae9cbba04d44298c992f2bf7de54aa1'


def _load():
    """Keep all earlier start records reproducible by driver_exit.py."""
    path = Path(__file__).resolve().with_name('driver_exit.py')
    if path.resolve(strict=True) != path or hashlib.sha256(path.read_bytes()).hexdigest() != BASE_HASH:
        raise ValueError('unexpected monitor source')
    spec = importlib.util.spec_from_file_location('_final_schedule_monitor', path)
    monitor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(monitor)
    monitor.MONITOR = MONITOR
    monitor.RESULT = {DRIVER: 'knot-result.json'}
    return monitor


def _execution(argv):
    monitor = _load()
    flags = ['--through' + str(n) for n in (110, 166, 197, 286, 355, 567, 715, 1001, 1128, 1350, 1363, 1392, 1404)]
    monitor.need(len(argv) == 50 and argv[3:5] == [DRIVER, '--build']
                 and argv[6:45:3] == flags
                 and argv[45] == '--review-sha256' and argv[47:] == ['--last','1417','--execute']
                 and all(re.fullmatch(r'[0-9a-f]{64}', argv[k]) for k in (*range(8, 45, 3), 46))
                 and all(Path(argv[k]).is_absolute() for k in (5, *range(7, 45, 3))),
                 'expected scheduled HOL target execution')
    return monitor


def verify(argv):
    return _execution(argv).verify(argv)


if __name__ == '__main__':
    argv = sys.orig_argv[:3] + sys.argv[1:]
    base = _execution(argv)
    base.need(sys.orig_argv[:4] == [sys.executable, '-B', '-u', MONITOR], 'wrong monitor command')
    sys.exit(base.run(argv))
