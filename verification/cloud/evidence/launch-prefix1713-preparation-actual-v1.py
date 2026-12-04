"""Root one-shot admission and execution of the reviewed preparation recipe.

This copies/audits the stopped Main prefix; it does not run a proof tool or
create a kernel certificate. All previous failed outcomes remain failures.
"""
import datetime
import fcntl
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys

BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = BASE / 'evidence/failed-main-prefix1713-preparation-actual-v1'
CHECKED = {}


def require(test, message):
    if not test:
        raise RuntimeError(message)


def now():
    return datetime.datetime.now(datetime.timezone.utc).isoformat()


def checked(path, digest):
    path = Path(path)
    require(path.resolve(strict=True) == path, 'noncanonical input: ' + str(path))
    with path.open('rb') as stream:
        value = hashlib.file_digest(stream, 'sha256').hexdigest()
    require(value == digest, 'changed input: ' + str(path))
    CHECKED[str(path)] = value
    return path


def load(path, digest):
    path = checked(path, digest)
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == digest, 'changed parse buffer')
    return json.loads(data)


def save(name, value):
    with (OUT / name).open('x') as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write('\n')
        stream.flush()
        os.fsync(stream.fileno())


require(sys.flags.isolated and sys.flags.optimize == 0 and sys.dont_write_bytecode,
        'isolated unoptimized Python -I -B required')
for key, value in os.environ.items():
    require(not value or not (key in ('COQPATH', 'ROCQPATH', 'OCAMLPARAM', 'OCAMLRUNPARAM',
                                      'GLIBC_TUNABLES', 'PYTHONOPTIMIZE') or key.startswith(('LD_', 'DYLD_'))),
            'active runtime override: ' + key)
candidate_path = BASE / 'failed-main-prefix1713-preparation-launch-candidate-v1.json'
candidate = load(candidate_path, '29458bba2de7a8f7ece7feae536cdb9012aa65cc7982ca7f4f26afacda370558')
review = load(BASE / 'failed-main-prefix1713-root-launch-candidate-review-v1.json',
              'e4c1a4b2d7df63ee8a07a7a8bcf8cb7adcec09aafa1e267649c3fa23dc0e810b')
require(review['source_review_passed'] is True and review['proof_acceptance'] is False,
        'review boundary changed')
for path, digest in review['checked_files'].items():
    checked(path, digest)
for path, digest in candidate['expected_input_sha256_except_self'].items():
    checked(path, digest)
require(set(candidate['runner_input_paths']) ==
        set(candidate['expected_input_sha256_except_self']) | {str(candidate_path)}, 'input coverage')
require(Path(sys.executable).resolve() == Path(candidate['python']['path']), 'Python identity')

native_collection = load(BASE / 'evidence/native-conagua-default-actual-launch-v1/outer-session-collection.json',
                         'b48ef569256b5a0029814e2210b58d51fae530c93afca8d392a753be98f277ff')
rocq_collection = load(BASE / 'evidence/persistent-string-promotion-actual-launch-v1/outer-session-collection.json',
                       '3fc4027fafa0f35dd5b3d99981e6e0e3a87ef283b3e92a6e61cdaff28415258d')
for item, session in ((native_collection, 2970), (rocq_collection, 58410)):
    require(type(item['tool_result']['exit_code']) is int and item['tool_result']['exit_code'] == 1,
            'predecessor failed exit changed')
    require(item['session_id'] == session, 'predecessor session changed')
absence = load(BASE / 'evidence/persistent-string-promotion-actual-launch-v1/failed-all-groups-absence.json',
               '091d50ee6355b9e1b39d012b5c07dfc15c501837591973004c198572815ba374')
require(absence['members'] == [] and absence['errors'] == [] and absence['disappeared'] == [],
        'prior absence failed')
groups = {159566}
for item in absence['leaders']:
    leader = item['leader']
    groups.add(leader['pgrp'])
scan = {'started_utc': now(), 'groups': sorted(groups), 'observations': [], 'members': [],
        'errors': [], 'disappeared': []}
for path in Path('/proc').iterdir():
    if not path.name.isdigit():
        continue
    try:
        raw = (path / 'stat').read_text()
        fields = raw[raw.rindex(')') + 2:].split()
        row = {'pid': int(path.name), 'state': fields[0], 'ppid': int(fields[1]),
               'pgrp': int(fields[2]), 'start_ticks': int(fields[19]), 'raw_stat': raw}
        scan['observations'].append(row)
        if row['pgrp'] in groups:
            scan['members'].append(row)
    except FileNotFoundError:
        scan['disappeared'].append(str(path))
    except Exception as error:
        scan['errors'].append({'path': str(path), 'error': repr(error)})
scan['finished_utc'] = now()
require(not scan['members'] and not scan['errors'] and not scan['disappeared'], 'live group absence failed')

fresh = [OUT, Path(candidate['build']), Path(candidate['outer_evidence']), Path(candidate['outer_log'])]
for path in fresh:
    require(not os.path.lexists(path), 'destination exists: ' + str(path))
    require(path.parent.resolve(strict=True) == path.parent, 'destination parent alias')
    require(stat.S_ISDIR(path.parent.stat().st_mode), 'destination parent not directory')
meminfo = Path('/proc/meminfo').read_text()
host_available = int(next(line.split()[1] for line in meminfo.splitlines() if line.startswith('MemAvailable:'))) * 1024
cg_limit_raw = Path('/sys/fs/cgroup/memory.max').read_text().strip()
cg_current = int(Path('/sys/fs/cgroup/memory.current').read_text())
require(cg_limit_raw != 'max', 'reviewed finite cgroup limit required')
cg_limit = int(cg_limit_raw)
headroom = min(host_available, cg_limit - cg_current)
disk_free = shutil.disk_usage('/workspace').free
require(headroom >= 9 * 2**30 and disk_free >= 4 * 2**30, 'resource admission failed')
with open(candidate['shared_lock'], 'a') as lock:
    fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
    fcntl.flock(lock, fcntl.LOCK_UN)
OUT.mkdir()
save('preflight.json', {'schema': 'failed_main_prefix1713_preparation_actual_preflight_v1',
     'recorded_utc': now(), 'checked_inputs': CHECKED, 'command_argv': candidate['command_argv'],
     'prior_groups_absence': scan, 'fresh_paths': list(map(str, fresh)),
     'memory': {'host_available': host_available, 'cgroup_limit': cg_limit, 'cgroup_current': cg_current,
                'available_headroom': headroom, 'required_headroom': 9 * 2**30},
     'disk_free_bytes': disk_free, 'root_serial_slot_assigned': True,
     'actual_proof_execution': False, 'proof_acceptance': False, 'full_port_complete': False})
started = now()
with open(candidate['outer_log'], 'xb') as stream:
    result = subprocess.run(candidate['command_argv'], cwd=candidate['cwd'], stdout=stream, stderr=subprocess.STDOUT)
outcome = {'schema': 'failed_main_prefix1713_preparation_actual_outer_outcome_v1',
           'started_utc': started, 'finished_utc': now(), 'outer_exit_code': result.returncode,
           'command_argv': candidate['command_argv'], 'outer_log': candidate['outer_log'],
           'actual_proof_execution': False, 'proof_acceptance': False, 'full_port_complete': False}
save('outer-outcome.json', outcome)
print(json.dumps(outcome, sort_keys=True))
sys.exit(result.returncode)
