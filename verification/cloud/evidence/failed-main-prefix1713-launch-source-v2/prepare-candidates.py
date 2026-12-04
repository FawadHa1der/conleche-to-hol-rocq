#!/usr/bin/env python3
"""Repository-only successor recipes; never inspect a live proof path or archive."""
import ast
import copy
import datetime
import hashlib
import json
import os
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq')
BASE = ROOT / 'verification/cloud'
OUT = BASE / 'evidence/failed-main-prefix1713-launch-source-v2'
CHECKED = {}
FLAGS = {'proof_acceptance': False, 'full_port_complete': False, 'usable_as_origin': False}


def require(value, message):
    if not value:
        raise RuntimeError(message)


def data(path):
    path = Path(path).absolute()
    require(path.is_relative_to(ROOT) and '..' not in path.parts, 'repository metadata/source only')
    require(not str(path).endswith(('.tar.gz', '.tar', '.vo', '.vos', '.vok', '.glob')), 'archive/object read forbidden')
    raw = path.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    if str(path) in CHECKED:
        require(CHECKED[str(path)] == digest, 'changed retained input: ' + str(path))
    CHECKED[str(path)] = digest
    return raw


def read(path, digest=None):
    raw = data(path)
    if digest is not None:
        require(hashlib.sha256(raw).hexdigest() == digest, 'input pin differs: ' + str(path))
    return json.loads(raw)


def sha(path):
    return hashlib.sha256(data(path)).hexdigest()


def ref(path, digest=None):
    return {'path': str(path), 'sha256': digest if digest is not None else sha(path)}


def save(path, value):
    raw = value.encode() if type(value) is str else (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with path.open('xb') as handle:
        handle.write(raw); handle.flush(); os.fsync(handle.fileno())
    path.chmod(0o444)
    return hashlib.sha256(raw).hexdigest()


clearance_path = BASE / 'rocq-failed-main-prefix-root-source-review-v3.json'
clearance = read(clearance_path, '4a1f0f927358c4d1e79f5eebf2f3511e4ae268e672160958de4344b4b2fe9c62')
require(clearance['source_review_passed'] is True and clearance['execution_authorization'] is False, 'root source boundary')
for path, digest in clearance['checked_files'].items():
    require(sha(path) == digest, 'root-reviewed source/control changed')
peer_path = BASE / 'rocq-failed-main-prefix-independent-source-review-v3.json'
peer = read(peer_path, '95294d5498610d85882908343996ad326092777410f6f89a66b7f4be0dd6397a')
old_prepare_path = BASE / 'failed-main-prefix1713-preparation-launch-candidate-v1.json'
old_execute_path = BASE / 'failed-main-prefix1713-execute-launch-candidate-v1.json'
old_prepare = read(old_prepare_path, '29458bba2de7a8f7ece7feae536cdb9012aa65cc7982ca7f4f26afacda370558')
old_execute = read(old_execute_path, '0c89784ce01edb069bc5973eb4d43948d0aa13317a44fcbc060a8dccda094dd9')
old_launch_review_path = BASE / 'failed-main-prefix1713-root-launch-candidate-review-v1.json'
read(old_launch_review_path, 'e4c1a4b2d7df63ee8a07a7a8bcf8cb7adcec09aafa1e267649c3fa23dc0e810b')
origin_path = BASE / 'failed-main-prefix1713-origin-spec-v1.json'
origin = read(origin_path, '8cc9b30e4bf298de5221141418685f2e2c809fadddbce5035c1f609606b78abf')
require(origin['schema'] == 'rocq_failed_main_prefix_origin_v2', 'unchanged origin schema')
require(len(origin['boundary']['completed']) == 1713 and len(origin['boundary']['reused']) == 269 and
        origin['boundary']['frontier'] == ['SourceParallelWorkerStopAvailability'], 'unchanged origin boundary')

terminal_dir = BASE / 'evidence/failed-main-prefix1713-preparation-actual-v1'
terminal_pins = {
    'outer-session-collection.json': '2d3f34a84a66ceda09187c818ebae969d0e6719658cb277ab9cfa9472b21bb66',
    'outer-outcome.json': 'e1da73d020fc7b8181bd1c306abe25d9b9485883440e7a7220aa5ed3660b6ffa',
    'post-terminal-group-absence.json': '05b8e3694edf33d48cc5e7e34cf12a7b1a8f8492535e8f82df0997654feb9e06',
    'root-failure-observation.json': '65e2d9a51bd5f9924f023ad3c6f9281cb326df9548ca27b2c41042fc0d1a6502',
}
collection, outcome, absence, diagnosis = [read(terminal_dir / name, digest) for name, digest in terminal_pins.items()]
require(type(collection['session_id']) is int and collection['session_id'] == 21440 and
        type(collection['tool_result']['exit_code']) is int and collection['tool_result']['exit_code'] == 1,
        'collected predecessor exit differs')
require(json.loads(collection['tool_result']['output']) == outcome and outcome['outer_exit_code'] == 1 and
        outcome['command_argv'] == old_prepare['command_argv'], 'predecessor outcome/recipe linkage differs')
require(diagnosis['build_directory_created'] is False and diagnosis['actual_proof_tools_run'] is False and
        diagnosis['receipt_status'] == 'command_failed' and diagnosis['collected_outer_exit'] == 1 and
        diagnosis['failure'] == 'RuntimeError: unlisted archive member: preservation/inventory-before.json',
        'exact failed preparation diagnosis differs')
require(diagnosis['outer_collection'] == ref(terminal_dir / 'outer-session-collection.json') and
        diagnosis['group_absence'] == ref(terminal_dir / 'post-terminal-group-absence.json'), 'diagnosis links differ')
snapshot_pins = {}
for original, row in diagnosis['diagnostic_snapshots'].items():
    raw = data(row['snapshot'])
    require(len(raw) == row['bytes'] and hashlib.sha256(raw).hexdigest() == row['sha256'], 'failed snapshot differs')
    snapshot_pins[row['snapshot']] = row['sha256']
receipt = read(terminal_dir / 'failed-attempt/receipt.json', 'ee60a93ea6d9bb571462c3d29f579043ece40759ac69f2d5d07e2504a7e6b55f')
require(receipt['status'] == 'command_failed' and type(receipt['exit_code']) is int and receipt['exit_code'] == 1 and
        'outputs' not in receipt and 'stop_action' not in receipt, 'failed receipt status differs')
require(absence['leader'] == receipt['leader'] and absence['receipt']['sha256'] == sha(terminal_dir / 'failed-attempt/receipt.json') and
        absence['members'] == [] and absence['errors'] == [] and absence['disappeared'] == [] and
        len(absence['observations']) == 168, 'recorded predecessor absence differs')
for row in absence['observations']:
    fields = row['raw_stat'][row['raw_stat'].rindex(')') + 2:].split()
    require(row['pid'] == int(row['raw_stat'].split(' ', 1)[0]) and row['state'] == fields[0] and
            row['ppid'] == int(fields[1]) and row['pgrp'] == int(fields[2]) and
            row['start_ticks'] == int(fields[19]) and row['pgrp'] != receipt['leader']['pgrp'], 'raw absence row differs')
for value in (collection, outcome, absence, diagnosis, receipt):
    require(value['proof_acceptance'] is False and value['full_port_complete'] is False, 'predecessor false boundary')

source_changes = {
    'rocq_failed_main_prefix_common_v2.py': ('rocq_failed_main_prefix_common_v3.py', 'f25b01ef11fd2512b8c3d0295a6ed765f63ad65c81d3f15987a9bf91b1b17e79'),
    'rocq_failed_main_prefix_v2.py': ('rocq_failed_main_prefix_v3.py', 'e366955caf431a3edc988dfeec8b02f7290b7dce6c52697f11294deac472f5ae'),
    'review_rocq_failed_main_prefix_v2.py': ('review_rocq_failed_main_prefix_v3.py', 'a59f36b262d0b9f249a20c3c1c3db6fddee844d8b12ce19e9a1404c89dfb3551'),
}
source_pins = copy.deepcopy(old_prepare['source_pins'])
for old, (new, digest) in source_changes.items():
    del source_pins[old]; source_pins[new] = digest
for name, digest in source_pins.items():
    require(sha(BASE / name) == digest, 'source pin differs: ' + name)

old_guard_path = Path(old_prepare['guard_program']['path'])
old_guard = data(old_guard_path).decode()
require(sha(old_guard_path) == old_prepare['guard_program']['sha256'], 'old guard differs')
old_producer = str(BASE / 'rocq_failed_main_prefix_v2.py')
producer = str(BASE / 'rocq_failed_main_prefix_v3.py')
producer_sha = source_pins['rocq_failed_main_prefix_v3.py']
guard = old_guard.replace(old_producer, producer).replace(old_prepare['source_pins']['rocq_failed_main_prefix_v2.py'], producer_sha)
ast.parse(guard)
guard_path = OUT / 'guard-program-v2.py'; save(guard_path, guard)
python = old_prepare['python']
def guarded(script, *args):
    return [python['path'], '-I', '-B', '-c', guard, script, source_pins[Path(script).name], *args]

build = '/workspace/.proof-native/worker-count-decision-prefix1713-v2'
prepare_path = BASE / 'failed-main-prefix1713-preparation-launch-candidate-v2.json'
execute_path = BASE / 'failed-main-prefix1713-execute-launch-candidate-v2.json'
pins = copy.deepcopy(old_prepare['expected_input_sha256_except_self'])
for old, (new, digest) in source_changes.items():
    del pins[str(BASE / old)]; pins[str(BASE / new)] = digest
for old_path in (old_guard_path, Path(old_prepare['root_source_clearance']['path']),
                 BASE / 'rocq-failed-main-prefix-independent-source-review-v2.json'):
    del pins[str(old_path)]
for path in (guard_path, clearance_path, peer_path, old_prepare_path, old_execute_path, old_launch_review_path,
             BASE / 'rocq-failed-main-prefix-source-preparation-v3.json',
             BASE / 'evidence/failed-main-prefix-candidate-v3/source-freeze.json'):
    pins[str(path)] = sha(path)
pins.update({str(terminal_dir / n): h for n, h in terminal_pins.items()}); pins.update(snapshot_pins)
inputs = sorted([*pins, str(prepare_path)])
controls = old_prepare['output_coverage']['outer_runner_hashes_exact_bounded_controls']
outputs = [build + '/' + name for name in controls]
child = guarded(producer, 'prepare', '--origin-spec', str(origin_path), '--origin-spec-sha256', sha(origin_path), '--build', build)
runner_args = ['--cwd', str(ROOT), '--evidence', '/workspace/.proof-native/worker-count-decision-prefix1713-prepare-v2-evidence',
               '--timeout', '1800', '--rss-gib', '2', '--reserve-gib', '7', '--lock', old_prepare['shared_lock']]
for path in inputs: runner_args += ['--input', path]
for path in outputs: runner_args += ['--output', path]
outer = guarded(str(BASE / 'linux_job.py'), *runner_args, '--', *child)
scheduling = {'scope': 'Known failed preparation is only a scheduling predecessor; not an accepted proof or build.',
    'session_id': 21440, 'collected_exit_code': 1, 'status': 'command_failed',
    'failure': diagnosis['failure'], 'build_directory_created': False,
    'controls': {name: ref(terminal_dir / name) for name in terminal_pins},
    'diagnostic_snapshots': snapshot_pins, 'leader': receipt['leader'],
    'recorded_absence_rows': 168, 'fresh_live_group_absence_required_at_launch': True,
    'any_later_serial_job_requires_its_own_terminal_collection_and_absence': True,
    'failure_is_accepted': False, **FLAGS}
common_updates = {'build': build, 'root_source_clearance': ref(clearance_path),
    'independent_source_clearance': ref(peer_path), 'source_pins': source_pins,
    'guard_program': ref(guard_path), 'scheduling_predecessor': scheduling,
    'preserved_predecessor_recipes': {'prepare': ref(old_prepare_path), 'execute': ref(old_execute_path),
                                    'root_review': ref(old_launch_review_path)},
    'new_request_schema': 'rocq_failed_main_prefix_request_v3',
    'origin_input_schema_unchanged': 'rocq_failed_main_prefix_origin_v2'}
prepare = copy.deepcopy(old_prepare); prepare.update(common_updates)
prepare.update(schema='failed_main_prefix1713_preparation_launch_candidate_v2', command_argv=outer,
    producer_command_argv=child, outer_log='/workspace/.proof-native/cloud-bootstrap/main-prefix1713-prepare-v2.log',
    outer_evidence='/workspace/.proof-native/worker-count-decision-prefix1713-prepare-v2-evidence',
    runner_input_paths=inputs, expected_input_sha256_except_self=pins, runner_expected_output_paths=outputs)
prepare['prelaunch_requirements'].insert(1, 'Verify pinned session21440 exit1 and recorded168-row absence; repeat live predecessor-group absence, and collect any later serial job before launch. This is scheduling only.')
save(prepare_path, prepare)
execute = copy.deepcopy(old_execute); execute.update(common_updates)
execute.update(schema='failed_main_prefix1713_execute_launch_candidate_v2', preparation_candidate=ref(prepare_path),
    command_argv_template=guarded(producer, 'execute', '--build', build, '--request-sha256', {'requires': 'actual_verified_request_sha256'},
                                 '--preflight-sha256', {'requires': 'actual_verified_preflight_sha256'}),
    outer_log='/workspace/.proof-native/cloud-bootstrap/main-prefix1713-execute-v2.log', inner_evidence=build + '/evidence')
execute['expected_runtime_environment']['HOME'] = build + '/runtime-home'
execute['expected_runtime_environment']['TMPDIR'] = build + '/runtime-tmp'
save(execute_path, execute)
require(prepare['origin_spec'] == execute['origin_spec'] == old_prepare['origin_spec'], 'origin changed')
require(prepare['outer_policy'] == old_prepare['outer_policy'], 'preparation resource policy changed')
for key in ('dependency_policy', 'kernel_policy', 'exact_roles', 'maximum_measured_admission_requirement_bytes',
            'whole_recursive_kernel_targets', 'whole_recursive_kernel_modules'):
    require(execute[key] == old_execute[key], 'execute recipe changed: ' + key)
for key in ('new_request_sha256', 'new_preflight_sha256', 'command_argv', 'actual_runtime_environment_manifest_sha256'):
    require(execute[key] is None, 'actual execute anchor invented')
require(execute['launchable'] is False and prepare['actual_preparation'] is False, 'source scope changed')
for path, digest in list(CHECKED.items()):
    require(sha(path) == digest, 'terminal source/control recheck differs')
report = {'schema': 'failed_main_prefix1713_launch_source_preparation_v2',
    'status': 'concrete_source_candidates_pending_independent_and_root_review',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(), 'generator': ref(Path(__file__)),
    'root_source_clearance': ref(clearance_path), 'independent_source_clearance': ref(peer_path),
    'origin_spec': ref(origin_path), 'preparation_candidate': ref(prepare_path), 'execute_candidate': ref(execute_path),
    'guard_program': ref(guard_path), 'checked_files': CHECKED, 'checked_input_count': len(CHECKED),
    'runner_input_count': len(inputs), 'bounded_control_output_count': len(outputs),
    'source_code_version': 3, 'recipe_version': 2, 'origin_spec_unchanged': True,
    'boundary': {'completed': 1713, 'compiled': 1444, 'reused_partial_certificate': 269,
                 'frontier': origin['boundary']['frontier'], 'excluded_suffix': origin['boundary']['suffix']},
    'historical_metadata_reused_from_frozen_recipe': True, 'archive_or_object_bytes_read': False,
    'actual_native_path_or_prefix_read': False, 'actual_path_absence_or_alias_checks_performed': False,
    'actual_preparation': False, 'actual_execution': False, 'guard_executed': False,
    'proof_lock_acquired': False, 'resource_admission': False, **FLAGS}
report_sha = save(OUT / 'source-preparation.json', report)
print(json.dumps({'preparation_candidate': ref(prepare_path), 'execute_candidate': ref(execute_path),
                  'source_preparation_sha256': report_sha, 'runner_inputs': len(inputs),
                  'bounded_outputs': len(outputs), **FLAGS}, sort_keys=True))
