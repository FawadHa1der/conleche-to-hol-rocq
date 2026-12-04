"""Root serial launch of the reviewed 694-module promotion closure, V3.

Preserves V1/V2 and the exact694 recipe. Scheduling accepts only the pinned
native admitted-declaration failure plus recorded/live group absence; not native acceptance.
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

# This exact failed native phase is terminal, but is NOT accepted. The queue
# transition is scheduling only; the unchanged694 recipe does not depend on
# accepting native admitted declarations or retrying the native build.
collection = BASE / 'evidence/native-conagua-default-actual-launch-v1/outer-session-collection.json'
outcome = collection.parent / 'outer-outcome.json'
receipt_path = NATIVE / 'receipt.json'
phase_path = Path('/workspace/.proof-native/native-core-attempts/conagua-default-v1/phase.json')
recorded_absence = collection.parent / 'post-terminal-group-absence.json'
diagnosis_path = BASE / 'evidence/native-conagua-default-failure-v1/root-failure-observation.json'
native_pins = {
    str(collection): 'b48ef569256b5a0029814e2210b58d51fae530c93afca8d392a753be98f277ff',
    str(outcome): '6c71e0846a9acb5e6f4aa5e3fce99ae9807d6f802764ea8e1330507ea22b9fa5',
    str(receipt_path): 'db73551a6ff00bfbff6e8e2734f79fed2a57ddc6fd893de17de81b5638bd0d80',
    str(NATIVE / 'request.json'): '351bc2a96e3fed4d96c1b300466d786c1d659f45682f0d4b847faa2b8396d8b5',
    str(NATIVE / 'command.log'): '93946c84adafb35d119166f53ab86de19569acfbbf7b1ddfaf86085aed1294bd',
    str(phase_path): '0213231f35d7459c94bc6052f27c7aab858fd2d8dc9323435568b167c85bf777',
    str(phase_path.parent / 'build.log'): '72f745e2edf9476006507133fa5bcbda511f7dda703f83dbef989ebdcfd6b383',
    str(phase_path.parent / 'freshness.log'): 'ec1ea2e4c4922b391563147b7d63fd70b851d0aecc7a01b359b9c7c6ad5e167d',
    str(recorded_absence): '82f959d6b8cdbb7a9dac65d6ce29f508e71cdf5496af543feb8e73b198996702',
    str(diagnosis_path): '26f8abadd4932a1b520dad5fb3c2e294abfc93c0f612a724ebbdce41425a1dbb',
}
for path, digest in native_pins.items():
    check(path, digest)


def verify_native_failure(collected, terminal, receipt, initial, phase, absence, diagnosis):
    """Pure gate over the separately hash-pinned terminal metadata only."""
    assert collected['schema'] == 'native_conagua_default_actual_outer_session_collection_v1'
    assert type(collected['session_id']) is int and collected['session_id'] == 2970
    assert type(collected['tool_result']['exit_code']) is int and collected['tool_result']['exit_code'] == 1
    assert json.loads(collected['tool_result']['output']) == terminal
    assert terminal['schema'] == 'native_conagua_default_actual_outer_outcome_v1'
    assert type(terminal['outer_exit_code']) is int and terminal['outer_exit_code'] == 1
    assert type(receipt['exit_code']) is int and receipt['exit_code'] == 1
    assert type(receipt['schema']) is int and receipt['schema'] == 1
    assert type(initial['schema']) is int and initial['schema'] == 1
    assert receipt['status'] == 'command_failed' and receipt['failure'] == 'RuntimeError: nonzero command exit'
    assert 'outputs' not in receipt and 'stop_action' not in receipt and 'emergency_stop' not in receipt
    assert initial['status'] == 'not_started' and initial['exit_code'] is None and initial['failure'] is None
    for key in ('command', 'cwd', 'runner_sha256', 'inputs', 'expected_outputs', 'executable', 'policy', 'started_utc'):
        assert initial[key] == receipt[key]
    assert terminal['command_argv'][terminal['command_argv'].index('--') + 1:] == receipt['command']
    assert type(phase['schema']) is int and phase['schema'] == 1
    assert phase['phase'] == 'conagua' and phase['status'] == 'failed'
    assert phase['error'] == 'RuntimeError: Compiler reported an admitted declaration'
    assert len(phase['commands']) == 2
    assert all(type(command['exit_code']) is int and command['exit_code'] == 0 for command in phase['commands'])
    assert phase['commands'][0]['log'] == 'build.log' and phase['commands'][1]['log'] == 'freshness.log'
    assert phase['commands'][0]['log_sha256'] == '72f745e2edf9476006507133fa5bcbda511f7dda703f83dbef989ebdcfd6b383'
    assert phase['commands'][1]['log_sha256'] == 'ec1ea2e4c4922b391563147b7d63fd70b851d0aecc7a01b359b9c7c6ad5e167d'
    assert diagnosis['schema'] == 'native_conagua_default_failure_root_observation_v1'
    assert diagnosis['status'] == 'failed_on_upstream_admitted_declarations'
    assert type(diagnosis['outer_exit_code']) is int and diagnosis['outer_exit_code'] == 1
    assert type(diagnosis['outer_session_id']) is int and diagnosis['outer_session_id'] == 2970
    assert diagnosis['phase_error'] == phase['error'] and diagnosis['build_and_no_build_freshness_exit_codes'] == [0, 0]
    assert diagnosis['receipt_path'] == str(receipt_path) and diagnosis['receipt']['sha256'] == native_pins[str(receipt_path)]
    assert diagnosis['admitted_declarations'] == [{'name': 'ConLeche.model_exists', 'source_line': 123}, {'name': 'ConLeche.no_False_declaration', 'source_line': 132}]
    assert diagnosis['build_integrity_accepted'] is False and diagnosis['successful_native_audit_run'] is False
    assert absence['schema'] == 'native_conagua_post_terminal_group_absence_v1'
    assert absence['receipt'] == {'path': str(receipt_path), 'sha256': native_pins[str(receipt_path)]}
    assert absence['leader'] == receipt['leader']
    assert absence['members'] == [] and absence['errors'] == [] and absence['disappeared'] == [] and len(absence['observations']) == 165
    leader = receipt['leader']
    assert all(type(leader[key]) is int and leader[key] > 0 for key in ('pid', 'pgrp', 'start_ticks'))
    assert leader['pid'] == leader['pgrp']
    assert all(row['pgrp'] != leader['pgrp'] for row in absence['observations'])
    stamps = [phase['finished_utc'], receipt['finished_utc'], terminal['finished_utc'],
              collected['recorded_utc'], absence['started_utc'], absence['finished_utc']]
    stamps = [datetime.datetime.fromisoformat(value.replace('Z', '+00:00')) for value in stamps]
    assert all(value.tzinfo is not None for value in stamps) and stamps == sorted(stamps)
    for value in (collected, terminal, receipt, initial, phase, absence, diagnosis):
        assert value['proof_acceptance'] is False and value['full_port_complete'] is False
    return {'native_status': 'failed_on_upstream_admitted_declarations', 'collected_outer_exit': 1,
            'receipt_exit': 1, 'build_and_freshness_exit_codes': [0, 0],
            'failure_not_accepted': True, 'recorded_group_absence': True,
            'scope': 'Scheduling only; no native acceptance, warning waiver, retry or source change.'}


receipt = json.loads(receipt_path.read_text())
native_terminal = verify_native_failure(json.loads(collection.read_text()), json.loads(outcome.read_text()),
    receipt, json.loads((NATIVE / 'request.json').read_text()), json.loads(phase_path.read_text()),
    json.loads(recorded_absence.read_text()), json.loads(diagnosis_path.read_text()))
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
# Retain the exact failure controls through the live scheduling observations.
for path, digest in native_pins.items():
    check(path, digest)
OUT.mkdir()
save('preflight.json', {
    'schema': 'persistent_string_promotion_actual_launch_preflight_v1',
    'recorded_utc': now(), 'checked_inputs': checked, 'source_modules': 694,
    'expected_reuse': 577, 'expected_fresh': 117, 'prior_native_group_scan': scan,
    'native_failure_scheduling_gate': native_terminal, 'native_failure_control_sha256': native_pins,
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
