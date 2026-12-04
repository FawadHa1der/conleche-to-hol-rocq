"""External exact-buffer preimport guard; gate path and digest are root inputs.

Inert source candidate until separately reviewed. Usage after root authorization:
selected-python -I -B this-file canonical-root-gate-path root-gate-sha256
"""
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys

def require(value, message):
    if not value:
        raise RuntimeError(message)

def bind(path, digest):
    path = Path(path)
    require(path.is_absolute() and '..' not in path.parts, 'absolute unaliased source required')
    before = path.lstat()
    require(path.resolve(strict=True) == path and stat.S_ISREG(before.st_mode) and before.st_nlink == 1,
            'canonical exclusive regular input required: '+str(path))
    content = path.read_bytes(); after = path.lstat()
    require(hashlib.sha256(content).hexdigest() == digest, 'changed input: '+str(path))
    require(all(getattr(before,key) == getattr(after,key) for key in
                ('st_dev','st_ino','st_mode','st_nlink','st_size','st_mtime_ns','st_ctime_ns')),
            'input changed during exact-buffer read: '+str(path))
    return content

require(sys.flags.isolated and sys.flags.ignore_environment and sys.flags.no_user_site and
        sys.flags.optimize == 0 and sys.dont_write_bytecode, 'isolated unoptimized Python required')
for name, value in os.environ.items():
    require(not value or not (name in ('PYTHONPATH','PYTHONHOME','PYTHONSTARTUP','PYTHONOPTIMIZE',
            'COQPATH','ROCQPATH','OCAMLPARAM','OCAMLRUNPARAM','GLIBC_TUNABLES') or
            name.startswith(('LD_','DYLD_'))), 'active runtime override: '+name)
PYTHON = Path('/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12')
require(Path(sys.executable).resolve(strict=True) == PYTHON, 'selected interpreter differs')
bind(PYTHON, 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7')
CLOUD = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
LAUNCHER = CLOUD/'evidence/launch-prefix1713-preparation-actual-v3.py'
LAUNCHER_SHA = '1310040c1d48c735d1ae1c32b17b2d211a1280ead7e0488dce5f475725ecb908'
source = bind(LAUNCHER, LAUNCHER_SHA)
helper_pins = {str(CLOUD/'hol_remaining100_snapshot_v2.py'):'33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa',
               str(CLOUD/'linux_job.py'):'d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'}
for path, digest in helper_pins.items(): bind(path, digest)
bind(CLOUD/'failed-main-prefix1713-preparation-launch-candidate-v3.json',
     'fc0a88924b5a3b0a0df8e4e660df63f45067ce9cd252982b87a80183b8a514a0')
bind(CLOUD/'failed-main-prefix1713-root-launch-candidate-review-v3.json',
     '882da03661aa844dee01f505d431983890f48330fe40f5d242bfe1252f8cdb47')
require(len(sys.argv) == 3, 'exact root gate path and SHA arguments required')
gate_path, gate_sha = sys.argv[1:]
require(type(gate_path) is str and str(Path(gate_path)) == gate_path and Path(gate_path).is_absolute() and
        Path(gate_path).is_relative_to(CLOUD/'evidence') and Path(gate_path) != CLOUD/'evidence' and
        '..' not in Path(gate_path).parts, 'canonical repository evidence root gate required')
require(re.fullmatch('[0-9a-f]{64}', gate_sha) is not None, 'complete root gate SHA required')
bind(gate_path, gate_sha)
sys.argv = [str(LAUNCHER),'--root-scheduling-gate',gate_path,'--root-scheduling-gate-sha256',gate_sha]
exec(compile(source, str(LAUNCHER), 'exec', dont_inherit=True, optimize=0),
     {'__name__':'__main__','__file__':str(LAUNCHER),
      '_EXACT_BUFFER_GUARD':{'launcher':{'path':str(LAUNCHER),'sha256':LAUNCHER_SHA},
                            'helper_sha256':helper_pins}})
