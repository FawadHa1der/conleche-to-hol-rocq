"""Use the frozen waitpid monitor for the scheduled HOL decoder driver."""
import hashlib
import importlib.util
from pathlib import Path
import sys
import re

MONITOR = 'verification/cloud/hol_decoder_schedule_exit.py'
DRIVER = 'verification/cloud/hol_knot_decoder_schedule.py'
BASE_HASH = '50fc6a44d9320d6ffb869c279a80c1964ae9cbba04d44298c992f2bf7de54aa1'


def _load():
    """Keep all earlier start records reproducible by driver_exit.py."""
    path = Path(__file__).resolve().with_name('driver_exit.py')
    if path.resolve(strict=True) != path or hashlib.sha256(path.read_bytes()).hexdigest() != BASE_HASH:
        raise ValueError('unexpected monitor source')
    spec = importlib.util.spec_from_file_location('_decoder_schedule_monitor', path)
    monitor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(monitor)
    monitor.MONITOR = MONITOR
    monitor.RESULT = {DRIVER: 'knot-result.json'}
    return monitor


def _execution(argv):
    monitor = _load()
    flags = ['--through' + str(n) for n in (110, 166, 197, 286, 355, 567, 715)]
    monitor.need(len(argv) == 32 and argv[3:5] == [DRIVER, '--build']
                 and argv[6:27:3] == flags
                 and argv[27] == '--review-sha256' and argv[29] == '--last'
                 and re.fullmatch(r'[0-9]{3,4}', argv[30]) and str(int(argv[30])) == argv[30]
                 and 716 <= int(argv[30]) <= 1001 and argv[31] == '--execute'
                 and all(re.fullmatch(r'[0-9a-f]{64}', argv[k]) for k in (*range(8, 27, 3), 28))
                 and all(Path(argv[k]).is_absolute() for k in (5, *range(7, 27, 3))),
                 'expected scheduled HOL decoder execution')
    return monitor


def verify(argv):
    return _execution(argv).verify(argv)


if __name__ == '__main__':
    argv = sys.orig_argv[:3] + sys.argv[1:]
    base = _execution(argv)
    base.need(sys.orig_argv[:4] == [sys.executable, '-B', '-u', MONITOR], 'wrong monitor command')
    sys.exit(base.run(argv))
