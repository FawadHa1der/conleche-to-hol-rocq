import sys, os, hashlib, runpy
from pathlib import Path
if not sys.flags.isolated or not sys.flags.ignore_environment or not sys.flags.no_user_site or sys.flags.optimize != 0 or not sys.dont_write_bytecode:
    raise RuntimeError("isolated unoptimized Python with bytecode disabled required")
expected_python = '/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12'
expected_python_sha = 'fa67443527ed9647f760d807e2a38f26340757123e643c4639cf273ed15d5ea7'
actual_python = Path(sys.executable).resolve(strict=True)
if str(actual_python) != expected_python or hashlib.sha256(actual_python.read_bytes()).hexdigest() != expected_python_sha:
    raise RuntimeError("reviewed Python interpreter changed")
for name, value in os.environ.items():
    if value and (name in ("PYTHONPATH", "PYTHONHOME", "PYTHONSTARTUP", "COQPATH", "ROCQPATH", "OCAMLPARAM", "OCAMLRUNPARAM", "GLIBC_TUNABLES", "PYTHONOPTIMIZE") or name.startswith(("LD_", "DYLD_"))):
        raise RuntimeError("unsupported active launch override: " + name)
allowed = {'/workspace/conleche-to-hol-rocq/verification/cloud/linux_job.py': 'd6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6', '/workspace/conleche-to-hol-rocq/verification/cloud/rocq_failed_main_prefix_v4.py': '376c8d0a735f6815c970611c8229c7d079b71dad87c886d8de5cd5815c4275c6', '/workspace/conleche-to-hol-rocq/verification/cloud/review_rocq_failed_main_prefix_v4.py': '0cca100b6a3024c0d3a690ed29bef17153d831fa39f036208052cf578186cea2'}
if len(sys.argv) < 3 or sys.argv[1] not in allowed or sys.argv[2] != allowed[sys.argv[1]]:
    raise RuntimeError("exact reviewed script and digest required")
script = Path(sys.argv[1])
if script.resolve(strict=True) != script or hashlib.sha256(script.read_bytes()).hexdigest() != sys.argv[2]:
    raise RuntimeError("reviewed script path or bytes changed")
sys.argv = [str(script), *sys.argv[3:]]
sys.path.insert(0, str(script.parent))
runpy.run_path(str(script), run_name="__main__")
