"""Use the pinned waitpid monitor for the isolated 1128 AnyFuel branch."""
import hashlib
import json
from pathlib import Path
import sys
import hol_split_long_exit as base

MONITOR = 'verification/cloud/hol_anyfuel_exit.py'
DRIVER = 'verification/cloud/hol_knot_anyfuel.py'
ROOT = Path.cwd()
BASE = ROOT / 'verification/cloud'
OLD = Path('/workspace/.proof-native/hol-rows-1002-1128-v3')
BUILD = OLD.with_name('hol-anyfuel-1128-v1')
RESULT1128 = '8e532ac66afcc1723dc8dbab13a9f77e9c2a849a7c10a5fc3eeff5c94027366d'
REV1128 = 'e31098d1b19f8bace83446fe814c708a8a020ee2a76c21240f0f5c2fae43ea1f'
PINS = {
    BASE/'driver_exit.py': '50fc6a44d9320d6ffb869c279a80c1964ae9cbba04d44298c992f2bf7de54aa1',
    BASE/'hol_split_long_exit.py': '08b6ae49821f1042ddf447c8ebd52fa2ed035f1227ad8c5a742acf0e842da770',
    BASE/'evidence'/OLD.name/'driver-start.json': 'aaf810a53e146e331bb931e58fa6dd513e8dcd0d4cad14ee9277ec15800191cb',
}


def expected():
    for path, pin in PINS.items():
        if path != path.resolve(strict=True) or hashlib.sha256(path.read_bytes()).hexdigest() != pin:
            raise ValueError('wrong history launch or monitor')
    start = json.loads((BASE/'evidence'/OLD.name/'driver-start.json').read_bytes())
    old = start['argv']
    exe = Path(sys.executable).resolve(strict=True)
    if (hashlib.sha256(exe.read_bytes()).hexdigest() != start['interpreter_sha256']
            or old[:6] != [str(exe),'-B','-u','verification/cloud/hol_knot_history_retry.py',
                    '--build',str(OLD)] or old[-3:] != ['--last','1128','--execute']):
        raise ValueError('wrong interpreter or history argv')
    return [*old[:3],DRIVER,'--build',str(BUILD),*old[6:-5],'--through1128',str(OLD),
            RESULT1128,'--review-sha256',REV1128,'--last','1128','--execute']


def _execution(argv):
    if argv != expected() or Path(base.__file__).resolve() != BASE/'hol_split_long_exit.py':
        raise ValueError('unexpected command for additive replay')
    monitor = base._load()
    monitor.MONITOR = MONITOR
    monitor.RESULT = {DRIVER:'knot-result.json'}
    return monitor


def verify(argv):
    return _execution(argv).verify(argv)


if __name__ == '__main__':
    argv = sys.orig_argv[:3] + sys.argv[1:]
    control = _execution(argv)
    control.need(sys.orig_argv[:4] == [sys.executable,'-B','-u',MONITOR], 'wrong supervisor argv')
    sys.exit(control.run(argv))
