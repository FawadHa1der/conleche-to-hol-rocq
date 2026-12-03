"""Host launcher for the separately approved candidate-run retry."""
from pathlib import Path
import subprocess
import sys

repo = Path(__file__).resolve().parents[1]
label, *modules = sys.argv[1:]
assert modules
order = subprocess.check_output([
    'docker', 'exec', 'conleche-fidelity-audit', 'python3',
    '/tmp/hol-forward-forest-fast-deps.py', *modules
], text=True).split()
log = repo / 'verification/logs' / ('hol-' + label + '.log')
assert not log.exists()
with log.open('w') as stream:
    result = subprocess.run([
        'docker', 'exec', 'conleche-fidelity-audit', 'python3',
        '/work/port/verification/hol_inductive_forest_180_fork.py', *order
    ], stdout=stream, stderr=subprocess.STDOUT)
print('BOUNDED TARGET', result.returncode, log)
sys.exit(result.returncode)
