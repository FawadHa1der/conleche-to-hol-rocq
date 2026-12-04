"""Root one-shot admission and execution of the reviewed preparation recipe.

This copies/audits the stopped Main prefix; it does not run a proof tool or
create a kernel certificate. All previous failed outcomes remain failures.
"""
import datetime
import fcntl
import hashlib
import json
import os
import runpy
from pathlib import Path
import shutil
import stat
import subprocess
import sys

BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
OUT = BASE / 'evidence/failed-main-prefix1713-preparation-actual-v2'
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
                                      'GLIBC_TUNABLES', 'PYTHONOPTIMIZE', 'PYTHONPATH', 'PYTHONHOME', 'PYTHONSTARTUP') or key.startswith(('LD_', 'DYLD_'))),
            'active runtime override: ' + key)
candidate_path = BASE / 'failed-main-prefix1713-preparation-launch-candidate-v2.json'
candidate = load(candidate_path, '09637735e469535121e814f809dd8d5b1537af2b1936e7b3e306d37d0bd49908')
review = load(BASE / 'failed-main-prefix1713-root-launch-candidate-review-v2.json',
              'c7e01d0080d77dfd839b0bb4d398c6be16b591752da02f63bed030ca99b014e3')
require(review['source_review_passed'] is True and review['proof_acceptance'] is False,
        'review boundary changed')
for path, digest in review['checked_files'].items():
    checked(path, digest)
for path, digest in candidate['expected_input_sha256_except_self'].items():
    checked(path, digest)
require(set(candidate['runner_input_paths']) ==
        set(candidate['expected_input_sha256_except_self']) | {str(candidate_path)}, 'input coverage')
require(Path(sys.executable).resolve() == Path(candidate['python']['path']), 'Python identity')

# Exact later serial outcomes remain failures, not successful mathematical origins.
hol_dir = BASE/'evidence/hol-remaining100-actual-launch-v5'
hol_collection = load(hol_dir/'outer-session-collection.json', '01b1c4a89633c45857160a3b21f8944da0d4af074600767de951d12aa0773dec')
hol_outcome = load(hol_dir/'outer-outcome.json', 'c0896c837a2acf8b83a85af12b50f351b43fbd868bef869c1aa95d9c752bbaf7')
hol_failure = load(hol_dir/'root-failure-observation.json', '29f7270e81eabd701504a6a89ce9342cd7bb7b3bafbecf6af209eb307eefe31e')
require(hol_collection['session_id'] == 18897 and type(hol_collection['tool_result']['exit_code']) is int and hol_collection['tool_result']['exit_code'] == 1, 'HOL collection')
require(json.loads(hol_collection['tool_result']['output']) == hol_outcome and hol_outcome['producer_exit_code'] == 1, 'HOL outcome')
require(hol_failure['actual_recipe_commands_started'] == 0 and all(not os.path.lexists(p) for p in hol_failure['absent_build_and_evidence_paths']), 'HOL pre-command failure boundary')
rocq_collection = load(BASE/'evidence/persistent-string-promotion-actual-launch-v2/outer-session-collection.json', 'a7ca1cd08ba3c68286cd046aca17b444a4113cb7ff5ee61b855a019e1de68c67')
require(rocq_collection['session_id'] == 84318 and type(rocq_collection['tool_result']['exit_code']) is int and rocq_collection['tool_result']['exit_code'] == 1, 'Rocq V2 collection')
load(BASE/'evidence/persistent-string-promotion-failure-v2/archive-manifest.json', '8d8b0b683783700225e3c663a587a65a2c2eaedf1a5632b5859fc1264c328d3d')
load(BASE/'evidence/persistent-string-promotion-generation2-preservation-collection-v1.json', '8c866fa446342a982e07160e7c664a89bd78d8996dc5552cff96e365fc804c90')
absence = load(hol_dir/'post-terminal-group-absence.json', 'e4dd2ab1d909b52e604a64defe0b406f0602e40d60953467e531f95b36953706')
require(not absence['members'] and not absence['errors'] and not absence['disappeared'], 'historical absence')
parser = checked(BASE/'evidence/launch-hol-remaining100-actual-v5.py', '0a4aa21c75c20a38c235bb9a3f2c2a5040aa862b3bc5899db0352e049a8eaef7')
ns = runpy.run_path(str(parser), run_name='root_serial_parser_definitions_only')
for row in absence['observations']:
    decoded = ns['parse_proc_stat'](str(row['pid']),row['raw_stat'])
    require(all(decoded[k] == row[k] for k in ('pid','pgrp','start_ticks','state')), 'historical raw process row')
try:
    scan = ns['scan_groups'](absence['leaders'])
except ns['GroupScanRefusal'] as error:
    with (BASE/'evidence/prefix1713-preparation-v2-root-scan-refusal.json').open('x') as stream:
        json.dump(error.report,stream,indent=2,sort_keys=True);stream.write('\n')
    raise
require(absence['launcher_pid'] not in [row['pid'] for row in scan['observations']], 'HOL launcher present')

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
save('preflight.json', {'schema': 'failed_main_prefix1713_preparation_actual_preflight_v2',
     'recorded_utc': now(), 'checked_inputs': CHECKED, 'command_argv': candidate['command_argv'],
     'prior_groups_absence': scan, 'fresh_paths': list(map(str, fresh)),
     'memory': {'host_available': host_available, 'cgroup_limit': cg_limit, 'cgroup_current': cg_current,
                'available_headroom': headroom, 'required_headroom': 9 * 2**30},
     'disk_free_bytes': disk_free, 'root_serial_slot_assigned': True,
     'actual_proof_execution': False, 'proof_acceptance': False, 'full_port_complete': False})
started = now()
with open(candidate['outer_log'], 'xb') as stream:
    result = subprocess.run(candidate['command_argv'], cwd=candidate['cwd'], stdout=stream, stderr=subprocess.STDOUT)
outcome = {'schema': 'failed_main_prefix1713_preparation_actual_outer_outcome_v2',
           'started_utc': started, 'finished_utc': now(), 'outer_exit_code': result.returncode,
           'command_argv': candidate['command_argv'], 'outer_log': candidate['outer_log'],
           'actual_proof_execution': False, 'proof_acceptance': False, 'full_port_complete': False}
save('outer-outcome.json', outcome)
print(json.dumps(outcome, sort_keys=True))
sys.exit(result.returncode)
