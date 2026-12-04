import sys, os, hashlib
from pathlib import Path
if not sys.flags.isolated or not sys.flags.ignore_environment or not sys.flags.no_user_site or sys.flags.optimize != 0 or not sys.dont_write_bytecode:
    raise RuntimeError("isolated unoptimized Python with bytecode disabled required")
expected_python = '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
expected_python_sha = 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
actual_python = Path(sys.executable).resolve(strict=True)
if str(actual_python) != expected_python or hashlib.sha256(actual_python.read_bytes()).hexdigest() != expected_python_sha:
    raise RuntimeError("reviewed Python interpreter changed")
for name, value in os.environ.items():
    if value and (name in ("COQPATH", "ROCQPATH", "OCAMLPARAM", "OCAMLRUNPARAM", "GLIBC_TUNABLES", "PYTHONOPTIMIZE") or name.startswith(("LD_", "DYLD_"))):
        raise RuntimeError("unsupported active launch override: " + name)
allowed = {'/workspace/conleche-to-hol-rocq/verification/cloud/linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6', '/workspace/conleche-to-hol-rocq/verification/cloud/preserve_native_conagua_failure_v4.py': '1df64db44e02dbdcc1623926e10e109823126c3371ceaf89cd0c08d75639dc5b'}
if len(sys.argv) < 3 or sys.argv[1] not in allowed or sys.argv[2] != allowed[sys.argv[1]]:
    raise RuntimeError("exact reviewed script and digest required")
script = Path(sys.argv[1])
if script.resolve(strict=True) != script:
    raise RuntimeError("reviewed script path changed")
raw = script.read_bytes()
if hashlib.sha256(raw).hexdigest() != sys.argv[2]:
    raise RuntimeError("reviewed script bytes changed")
sys.argv = [str(script), *sys.argv[3:]]
namespace = {"__name__": "__main__", "__file__": str(script), "__package__": None, "__spec__": None}
exec(compile(raw, str(script), "exec", dont_inherit=True, optimize=0), namespace)
