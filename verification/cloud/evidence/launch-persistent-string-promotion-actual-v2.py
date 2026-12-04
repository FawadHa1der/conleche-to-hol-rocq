"""Root serial launch of the reviewed 694-module promotion closure, V2.

Preserves unexecuted V1; explicitly rejects optimization before assert gates.
"""
from pathlib import Path
import datetime
import hashlib
import json
import os
import shutil
import subprocess
import sys

if sys.flags.optimize != 0 or os.environ.get('PYTHONOPTIMIZE'):
    raise RuntimeError('Python optimization is forbidden for launcher and inherited proof driver')

ROOT = Path('/workspace/conleche-to-hol-rocq')
BASE = ROOT / 'verification/cloud'
OUT = BASE / 'evidence/persistent-string-promotion-actual-launch-v1'
NATIVE = Path('/workspace/.proof-native/native-core-jobs-v1/conagua/20261204T062720-214457ab7b844ec0a7f93e59cbbafd99')


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def sha(path):
    with Path(path).open('rb') as handle:
        return hashlib.file_digest(handle, 'sha256').hexdigest()


def save(name, value):
    with (OUT / name).open('x') as handle:
        json.dump(value, handle, indent=2, sort_keys=True)
        handle.write('\n')


checked = {}


def check(path, digest):
    path = Path(path)
    assert sha(path) == digest, str(path)
    checked[str(path)] = digest


launch = BASE / 'persistent-string-promotion-root-launch-plan-v1.json'
check(launch, '0c8f25805c19558ac873ee9de709cdd7a3d2b8e66b01dd29483f1a6f9f79efdd')
contract = json.loads(launch.read_text())
argv = contract['command_argv']
review_path = BASE / 'persistent-string-promotion-root-launch-review-v1.json'
check(review_path, contract['root_launch_review_sha256'])
review = json.loads(review_path.read_text())
for path, digest in review['checked_inputs'].items():
    check(path, digest)
check(__file__, sha(__file__))
request = contract['expected_request']
encoded_request = (json.dumps(request, indent=2, sort_keys=True) + '\n').encode()
assert hashlib.sha256(encoded_request).hexdigest() == contract['expected_request_sha256']
check(request['partial_result'], contract['partial_certificate_sha256'])
check(argv[1], contract['driver_sha256'])
check(request['plan'], contract['plan_sha256'])
check(request['source_pins'], contract['source_pins_sha256'])
python = contract['python']
assert argv[0] == 'python3' and shutil.which('python3') == python['which_path']
assert str(Path(python['which_path']).resolve(strict=True)) == python['resolved_path']
check(python['resolved_path'], python['sha256'])
assert not any(os.environ.get(key) for key in ('COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM'))

# The prior actual process must have a collected terminal exit and no group
# members. The native completed auditor remains a separate acceptance gate.
collection = BASE / 'evidence/native-conagua-default-actual-launch-v1/outer-session-collection.json'
outcome = collection.parent / 'outer-outcome.json'
assert json.loads(collection.read_text())['tool_result']['exit_code'] == 0
assert json.loads(outcome.read_text())['outer_exit_code'] == 0
check(collection, sha(collection))
check(outcome, sha(outcome))
receipt_path = NATIVE / 'receipt.json'
receipt = json.loads(receipt_path.read_text())
assert receipt['exit_code'] == 0
check(receipt_path, sha(receipt_path))
leader = receipt['leader']
scan = {'started_utc': now(), 'leader': leader, 'observations': [], 'members': [], 'errors': [], 'disappeared': []}
for path in Path('/proc').iterdir():
    if not path.name.isdigit():
        continue
    try:
        raw = (path / 'stat').read_text()
        fields = raw[raw.rindex(')') + 2:].split()
        row = {'pid': int(path.name), 'pgrp': int(fields[2]), 'start_ticks': int(fields[19]), 'state': fields[0], 'raw_stat': raw}
        scan['observations'].append(row)
        if row['pgrp'] == leader['pgrp']:
            scan['members'].append(row)
    except FileNotFoundError:
        scan['disappeared'].append(int(path.name))
    except Exception as error:
        scan['errors'].append({'pid': int(path.name), 'error': str(error)})
scan['finished_utc'] = now()
assert not scan['members'] and not scan['errors']
host = {key: int(value.split()[0]) * 1024 for key, value in
        (line.split(':', 1) for line in Path('/proc/meminfo').read_text().splitlines())}
current = int(Path('/sys/fs/cgroup/memory.current').read_text())
limit = int(Path('/sys/fs/cgroup/memory.max').read_text())
headroom = min(host['MemAvailable'], limit - current)
disk_free = shutil.disk_usage(ROOT).free
assert headroom >= 11 * 1024**3 and disk_free >= 4 * 1024**3
build = Path(request['build'])
log = Path('/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v1.log')
for path in (build, log, OUT):
    assert not path.exists() and not path.is_symlink(), str(path)
assert not Path('/workspace/.proof-native/linux-name-promotion-reflag-v2').exists()
OUT.mkdir()
save('preflight.json', {
    'schema': 'persistent_string_promotion_actual_launch_preflight_v1',
    'recorded_utc': now(), 'checked_inputs': checked, 'source_modules': 694,
    'expected_reuse': 577, 'expected_fresh': 117, 'prior_native_group_scan': scan,
    'memory': {'host_available': host['MemAvailable'], 'cgroup_current': current,
               'cgroup_limit': limit, 'available_headroom': headroom, 'required_headroom': 11 * 1024**3},
    'disk_free_bytes': disk_free, 'command_argv': argv,
    'original_live_origin_chain_delegated_to_frozen_producer': True,
    'proof_acceptance': False, 'full_port_complete': False})
started = now()
with log.open('x') as handle:
    exit_code = subprocess.call(argv, cwd=ROOT, stdout=handle, stderr=subprocess.STDOUT,
                                env=dict(os.environ, PYTHONDONTWRITEBYTECODE='1'))
terminal = {
    'schema': 'persistent_string_promotion_actual_outer_outcome_v1',
    'started_utc': started, 'finished_utc': now(), 'outer_exit_code': exit_code,
    'command_argv': argv, 'outer_log': str(log),
    'expected_request_sha256': contract['expected_request_sha256'],
    'proof_acceptance': False, 'full_port_complete': False}
save('outer-outcome.json', terminal)
print(json.dumps(terminal), flush=True)
raise SystemExit(exit_code)
