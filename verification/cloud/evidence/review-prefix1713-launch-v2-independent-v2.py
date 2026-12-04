"""Repository-only independent review of V2 recipes; never execute the guard."""
import ast
import copy
import datetime
import hashlib
import json
import math
from pathlib import Path
import re

ROOT = Path('/workspace/conleche-to-hol-rocq')
BASE = ROOT / 'verification/cloud'
OUT = BASE / 'evidence/failed-main-prefix1713-independent-launch-review-v2'
CHECKED = {}


def need(value, message):
    if not value:
        raise RuntimeError(message)


def strict(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def constant(value):
        raise RuntimeError('nonfinite JSON constant')
    def number(value):
        result = float(value)
        need(math.isfinite(result), 'nonfinite JSON number')
        return result
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant, parse_float=number)


def raw(path, expected=None):
    path = Path(path)
    need(path.is_absolute() and path.is_relative_to(ROOT) and '..' not in path.parts,
         'repository-only read')
    need(not str(path).endswith(('.tar.gz', '.tar', '.vo', '.vos', '.vok', '.glob')), 'archive/object read forbidden')
    data = path.read_bytes()
    digest = hashlib.sha256(data).hexdigest()
    if expected is not None:
        need(digest == expected, 'input anchor differs: ' + str(path))
    if str(path) in CHECKED:
        need(CHECKED[str(path)] == digest, 'input changed: ' + str(path))
    CHECKED[str(path)] = digest
    return data


def read(path, expected=None):
    return strict(raw(path, expected))


def ref(path):
    path = Path(path)
    raw(path)
    return {'path': str(path), 'sha256': CHECKED[str(path)]}


pre_path = BASE / 'failed-main-prefix1713-preparation-launch-candidate-v2.json'
exe_path = BASE / 'failed-main-prefix1713-execute-launch-candidate-v2.json'
pre = read(pre_path, '09637735e469535121e814f809dd8d5b1537af2b1936e7b3e306d37d0bd49908')
exe = read(exe_path, '2faa588b160086eb5036b2a87171c233233dd8594e0eccd320b5ad7d303d23cd')
freeze = read(BASE / 'evidence/failed-main-prefix1713-launch-source-v2/source-freeze.json',
              '6ec10458528a2744ddd83873e9629743c35b6c606a756f26c80962a331148471')
for mapping in (freeze['checked_files'], freeze['files']):
    for path, digest in mapping.items():
        raw(path, digest)
need(len(freeze['checked_files']) == freeze['checked_input_count'] == 90, 'author source coverage')
old_pre_path = BASE / 'failed-main-prefix1713-preparation-launch-candidate-v1.json'
old_exe_path = BASE / 'failed-main-prefix1713-execute-launch-candidate-v1.json'
old_pre = read(old_pre_path, '29458bba2de7a8f7ece7feae536cdb9012aa65cc7982ca7f4f26afacda370558')
old_exe = read(old_exe_path, '0c89784ce01edb069bc5973eb4d43948d0aa13317a44fcbc060a8dccda094dd9')
root_path = BASE / 'rocq-failed-main-prefix-root-source-review-v3.json'
root = read(root_path, '4a1f0f927358c4d1e79f5eebf2f3511e4ae268e672160958de4344b4b2fe9c62')
need(root['source_review_passed'] is True and root['execution_authorization'] is False, 'root source boundary')
need(root['validation'] == {'actual_proof_tools_run': False, 'all_reported_passed': True,
                          'author_inherited_tests': 101, 'author_new_tests': 18,
                          'independent_additional_tests': 8}, 'root validation record')
origin_path = BASE / 'failed-main-prefix1713-origin-spec-v1.json'
origin = read(origin_path, '8cc9b30e4bf298de5221141418685f2e2c809fadddbce5035c1f609606b78abf')
need(origin['schema'] == 'rocq_failed_main_prefix_origin_v2', 'immutable origin schema')
boundary = origin['boundary']
need(len(boundary['completed']) == len(set(boundary['completed'])) == 1713 and
     len(boundary['reused']) == len(set(boundary['reused'])) == 269 and
     set(boundary['reused']) <= set(boundary['completed']) and
     len(set(boundary['completed']) - set(boundary['reused'])) == 1444 and
     boundary['frontier'] == ['SourceParallelWorkerStopAvailability'] and
     boundary['failed'] == boundary['suffix'][0] == 'SourceParallelWorkerQueueMutexAvailability' and
     len(boundary['suffix']) == 9 and not set(boundary['completed']) & set(boundary['suffix']), 'origin boundary')
plan = read(BASE / 'worker-count-decision-linux-dependencies-v2.json',
            'd0c8604262c3186588dfef9c214d0a5d804f348a79125913946eefe08626c34e')
actual_order = boundary['completed'] + boundary['suffix']
need(len(actual_order) == len(set(actual_order)) == 1722 and set(plan['order']) == set(actual_order), 'full module membership')
positions = {name: i for i, name in enumerate(actual_order)}
need(all(positions[dep] < positions[name] for name in actual_order for dep in plan['modules'][name]['imports']), 'actual boundary order is topological')
old_peer = read(BASE / 'failed-main-prefix1713-independent-launch-review-v1.json',
                '09cde5098fd54877b64ae60e80627332d53c42868e12571e144c6c7a2326bc68')
need(old_peer['source_review_passed'] is True and old_peer['candidate_origin'] == ref(origin_path), 'frozen actual order provenance')
selected = set(boundary['completed'])
need(all(set(plan['modules'][n]['imports']) <= selected for n in selected), 'closed prefix imports')
used = set().union(*(set(plan['modules'][n]['imports']) for n in selected))
need([n for n in boundary['completed'] if n not in used] == boundary['frontier'], 'complete kernel frontier')

new_sources = {
    'rocq_failed_main_prefix_common_v3.py': 'f25b01ef11fd2512b8c3d0295a6ed765f63ad65c81d3f15987a9bf91b1b17e79',
    'rocq_failed_main_prefix_v3.py': 'e366955caf431a3edc988dfeec8b02f7290b7dce6c52697f11294deac472f5ae',
    'review_rocq_failed_main_prefix_v3.py': 'a59f36b262d0b9f249a20c3c1c3db6fddee844d8b12ce19e9a1404c89dfb3551',
}
source_pins = {name: digest for name, digest in old_pre['source_pins'].items()
               if name not in {name.replace('_v3', '_v2') for name in new_sources}}
source_pins.update(new_sources)
for name, digest in source_pins.items():
    raw(BASE / name, digest)
producer = str(BASE / 'rocq_failed_main_prefix_v3.py')
producer_sha = new_sources['rocq_failed_main_prefix_v3.py']
old_guard = raw(old_pre['guard_program']['path'], old_pre['guard_program']['sha256']).decode()
guard_path = BASE / 'evidence/failed-main-prefix1713-launch-source-v2/guard-program-v2.py'
guard = raw(guard_path, '54e1d079fdb314870d4cdc3f8f130ef7dd024c903266ef600a2ad90df69df5cf').decode()
need(guard == old_guard.replace(str(BASE / 'rocq_failed_main_prefix_v2.py'), producer)
     .replace(old_pre['source_pins']['rocq_failed_main_prefix_v2.py'], producer_sha), 'guard semantic delta')
ast.parse(guard)
build = '/workspace/.proof-native/worker-count-decision-prefix1713-v2'
evidence = '/workspace/.proof-native/worker-count-decision-prefix1713-prepare-v2-evidence'
bootstrap = '/workspace/.proof-native/cloud-bootstrap/'
python = old_pre['python']['path']
def guarded(script, digest, suffix):
    return [python, '-I', '-B', '-c', guard, script, digest, *suffix]
child = guarded(producer, producer_sha, ['prepare', '--origin-spec', str(origin_path),
                '--origin-spec-sha256', CHECKED[str(origin_path)], '--build', build])
execute_template = guarded(producer, producer_sha, ['execute', '--build', build,
                    '--request-sha256', {'requires': 'actual_verified_request_sha256'},
                    '--preflight-sha256', {'requires': 'actual_verified_preflight_sha256'}])

terminal = BASE / 'evidence/failed-main-prefix1713-preparation-actual-v1'
control_names = ('outer-outcome.json', 'outer-session-collection.json', 'post-terminal-group-absence.json', 'root-failure-observation.json')
controls = {name: ref(terminal / name) for name in control_names}
documents = {name: read(value['path'], value['sha256']) for name, value in controls.items()}
diagnosis = documents['root-failure-observation.json']
snapshots = {}
for original, row in diagnosis['diagnostic_snapshots'].items():
    data = raw(row['snapshot'], row['sha256'])
    need(len(data) == row['bytes'], 'snapshot byte count')
    snapshots[row['snapshot']] = row['sha256']
need(len(snapshots) == 6, 'six exact diagnostic snapshots')
receipt = read(terminal / 'failed-attempt/receipt.json')
request = read(terminal / 'failed-attempt/request.json')
command_log = raw(terminal / 'failed-attempt/command.log').decode()
need(command_log.endswith('RuntimeError: unlisted archive member: preservation/inventory-before.json\n'), 'exact error log')
need(set(receipt['evidence_files']) == {'request.json', 'admission.json', 'command.log', 'samples.jsonl'}, 'failed raw file set')
for name, digest in receipt['evidence_files'].items():
    raw(terminal / 'failed-attempt' / name, digest)
need(receipt['command'] == old_pre['producer_command_argv'], 'failed producer argv')
need(receipt['expected_outputs'] == old_pre['runner_expected_output_paths'], 'failed expected outputs')
for field in ('command', 'cwd', 'executable', 'inputs', 'expected_outputs', 'policy', 'runner_sha256', 'started_utc'):
    need(receipt[field] == request[field], 'startup/terminal field linkage: ' + field)
need(request['status'] == 'not_started' and request['exit_code'] is None and request['failure'] is None, 'startup status')
need(set(receipt['inputs']) == set(old_pre['runner_input_paths']), 'failed input coverage')
for path, digest in old_pre['expected_input_sha256_except_self'].items():
    need(receipt['inputs'][path] == digest, 'failed input anchor')
need(receipt['inputs'][str(old_pre_path)] == CHECKED[str(old_pre_path)], 'failed candidate self anchor')


def timestamp(value):
    if value.endswith(' UTC'):
        return datetime.datetime.strptime(value, '%Y-%m-%d %H:%M:%S UTC').replace(tzinfo=datetime.timezone.utc)
    result = datetime.datetime.fromisoformat(value)
    need(result.tzinfo is not None, 'timezone required')
    return result


def verify_predecessor(sched, docs, rec):
    collection = docs['outer-session-collection.json']; outcome = docs['outer-outcome.json']
    absence = docs['post-terminal-group-absence.json']; diag = docs['root-failure-observation.json']
    need(type(collection['session_id']) is int and collection['session_id'] == 21440, 'exact failed session')
    need(type(collection['tool_result']['exit_code']) is int and collection['tool_result']['exit_code'] == 1, 'collected failure')
    need(strict(collection['tool_result']['output']) == outcome, 'collected outcome equality')
    need(type(outcome['outer_exit_code']) is int and outcome['outer_exit_code'] == 1 and
         outcome['command_argv'] == old_pre['command_argv'], 'failed literal outcome')
    need(rec['status'] == 'command_failed' and type(rec['exit_code']) is int and rec['exit_code'] == 1 and
         rec['failure'] == 'RuntimeError: nonzero command exit' and
         not any(k in rec for k in ('outputs', 'stop_action', 'emergency_stop')), 'failed receipt contract')
    need(diag['collected_outer_exit'] == 1 and type(diag['collected_outer_exit']) is int and
         diag['outer_session_id'] == 21440 and diag['receipt_status'] == 'command_failed' and
         diag['failure'] == 'RuntimeError: unlisted archive member: preservation/inventory-before.json' and
         diag['build_directory_created'] is False and diag['actual_proof_tools_run'] is False and
         diag['actual_kernel_certificate'] is False and diag['original_archive_modified'] is False, 'diagnosis contract')
    need(diag['outer_collection'] == controls['outer-session-collection.json'] and
         diag['group_absence'] == controls['post-terminal-group-absence.json'], 'diagnostic anchors')
    leader = rec['leader']
    need(set(leader) == {'pid', 'ppid', 'pgrp', 'rss_bytes', 'start_ticks', 'state'} and
         all(type(leader[n]) is int and leader[n] > 0 for n in ('pid', 'ppid', 'pgrp', 'start_ticks')) and
         type(leader['rss_bytes']) is int and leader['rss_bytes'] >= 0 and
         type(leader['state']) is str and len(leader['state']) == 1 and leader['pid'] == leader['pgrp'], 'leader identity')
    need(absence['leader'] == leader and absence['receipt']['sha256'] == CHECKED[str(terminal / 'failed-attempt/receipt.json')], 'absence linkage')
    need(absence['members'] == [] and absence['errors'] == [] and absence['disappeared'] == [] and
         type(absence['observations']) is list and len(absence['observations']) == 168, 'recorded complete absence')
    pids = set()
    for row in absence['observations']:
        need(type(row['raw_stat']) is str, 'raw stat string')
        raw_stat = row['raw_stat']; fields = raw_stat[raw_stat.rindex(')') + 2:].split()
        need(all(type(row[k]) is int for k in ('pid', 'ppid', 'pgrp', 'start_ticks')) and
             row['pid'] == int(raw_stat.split(' ', 1)[0]) and row['state'] == fields[0] and
             row['ppid'] == int(fields[1]) and row['pgrp'] == int(fields[2]) and row['start_ticks'] == int(fields[19]), 'raw process equality')
        need(row['pid'] not in pids and row['pgrp'] != leader['pgrp'] and row['pid'] != leader['pid'], 'owned group absent')
        pids.add(row['pid'])
    stamps = [rec['finished_utc'], outcome['finished_utc'], collection['recorded_utc'],
              absence['started_utc'], absence['finished_utc'], diag['recorded_utc']]
    need([timestamp(s) for s in stamps] == sorted(timestamp(s) for s in stamps), 'terminal observation order')
    for row in (collection, outcome, absence, diag, rec, sched):
        need(row['proof_acceptance'] is False and row['full_port_complete'] is False, 'predecessor false flags')
    expected = {'scope': 'Known failed preparation is only a scheduling predecessor; not an accepted proof or build.',
        'session_id': 21440, 'collected_exit_code': 1, 'status': 'command_failed',
        'failure': diag['failure'], 'build_directory_created': False, 'controls': controls,
        'diagnostic_snapshots': snapshots, 'leader': leader, 'recorded_absence_rows': 168,
        'fresh_live_group_absence_required_at_launch': True,
        'any_later_serial_job_requires_its_own_terminal_collection_and_absence': True,
        'failure_is_accepted': False, 'proof_acceptance': False, 'full_port_complete': False, 'usable_as_origin': False}
    need(sched == expected, 'exact scheduling record')


expected_inputs = dict(old_pre['expected_input_sha256_except_self'])
for name, digest in new_sources.items():
    del expected_inputs[str(BASE / name.replace('_v3', '_v2'))]
    expected_inputs[str(BASE / name)] = digest
for path in (old_pre['guard_program']['path'], old_pre['root_source_clearance']['path'],
             str(BASE / 'rocq-failed-main-prefix-independent-source-review-v2.json')):
    del expected_inputs[path]
for path in (guard_path, root_path, BASE / 'rocq-failed-main-prefix-independent-source-review-v3.json',
             old_pre_path, old_exe_path, BASE / 'failed-main-prefix1713-root-launch-candidate-review-v1.json',
             BASE / 'rocq-failed-main-prefix-source-preparation-v3.json',
             BASE / 'evidence/failed-main-prefix-candidate-v3/source-freeze.json'):
    expected_inputs[str(path)] = ref(path)['sha256']
expected_inputs.update({r['path']: r['sha256'] for r in controls.values()}); expected_inputs.update(snapshots)
external_deferred = {}
for path, digest in expected_inputs.items():
    if Path(path).is_relative_to(ROOT) and not path.endswith('.tar.gz'):
        raw(path, digest)
    else:
        need(old_pre['expected_input_sha256_except_self'][path] == digest, 'external historical anchor changed')
        external_deferred[path] = digest
need(len(expected_inputs) == 45 and len(external_deferred) == 5, 'exact expected input classes')


def verify_recipe(p, e, docs=documents, rec=receipt):
    for obj in (p, e):
        need(obj['source_pins'] == source_pins and obj['guard_program'] == ref(guard_path), 'source/guard pins')
        need(obj['origin_spec'] == ref(origin_path) and obj['origin_input_schema_unchanged'] == origin['schema'], 'unchanged origin')
        need(obj['new_request_schema'] == 'rocq_failed_main_prefix_request_v3', 'V3 request schema')
        need(obj['build'] == build and obj['prefix'] == old_pre['prefix'] and obj['cwd'] == str(ROOT), 'literal build/root paths')
        need(obj['python'] == old_pre['python'], 'same pinned Python contract')
        need(obj['root_source_clearance'] == ref(root_path) and obj['independent_source_clearance'] ==
             ref(BASE / 'rocq-failed-main-prefix-independent-source-review-v3.json'), 'source clearance anchors')
        for key in ('actual_execution', 'actual_preparation', 'actual_path_absence_or_alias_checks_performed',
                    'actual_prefix_or_failed_build_read', 'certificate_exists', 'proof_lock_acquired',
                    'resource_sufficiency_claimed', 'usable_as_origin', 'proof_acceptance', 'full_port_complete'):
            need(obj[key] is False, 'false source boundary: ' + key)
        need(obj['no_automatic_retry_or_resume'] is True, 'one shot only')
        verify_predecessor(obj['scheduling_predecessor'], docs, rec)
    need(p['schema'] == 'failed_main_prefix1713_preparation_launch_candidate_v2' and
         e['schema'] == 'failed_main_prefix1713_execute_launch_candidate_v2', 'recipe schemas')
    need(p['outer_policy'] == old_pre['outer_policy'] and p['outer_policy']['minimum_measured_admission_bytes'] == 9*2**30,
         'preparation limits')
    need(p['output_coverage'] == old_pre['output_coverage'], 'full producer coverage unchanged')
    inputs = sorted([*expected_inputs, str(pre_path)])
    outputs = [build + '/' + n for n in old_pre['output_coverage']['outer_runner_hashes_exact_bounded_controls']]
    need(p['expected_input_sha256_except_self'] == expected_inputs and p['runner_input_paths'] == inputs and
         len(inputs) == len(set(inputs)) == 46, 'exact input bindings')
    need(p['runner_expected_output_paths'] == outputs and len(outputs) == 8, 'exact bounded outputs')
    need(p['producer_command_argv'] == child, 'exact guarded preparation child')
    need(p['outer_evidence'] == evidence and p['outer_log'] == bootstrap + 'main-prefix1713-prepare-v2.log', 'fresh preparation names')
    need(p['shared_lock'] == old_pre['shared_lock'] and p['outer_runner'] == old_pre['outer_runner'], 'unchanged shared runner/lock')
    args = ['--cwd', str(ROOT), '--evidence', evidence, '--timeout', '1800', '--rss-gib', '2',
            '--reserve-gib', '7', '--lock', old_pre['shared_lock']]
    for path in inputs: args += ['--input', path]
    for path in outputs: args += ['--output', path]
    need(p['command_argv'] == guarded(str(BASE / 'linux_job.py'), source_pins['linux_job.py'], args + ['--', *child]), 'literal outer argv')
    for key in ('dependency_policy', 'kernel_policy', 'exact_roles', 'maximum_measured_admission_requirement_bytes',
                'whole_recursive_kernel_modules', 'whole_recursive_kernel_targets', 'terminal_elapsed_must_not_exceed_unchanged_role_cap'):
        need(e[key] == old_exe[key], 'execute invariant: ' + key)
    need(e['dependency_policy'] == {'reserve_bytes': 7*2**30, 'rss_cap_bytes': 2**30, 'timeout_seconds': 120} and
         e['kernel_policy'] == {'reserve_bytes': 7*2**30, 'rss_cap_bytes': 16*2**30, 'timeout_seconds': 3600}, 'exact proof limits')
    need(e['maximum_measured_admission_requirement_bytes'] == 23*2**30 and
         e['whole_recursive_kernel_modules'] == 1713 and e['whole_recursive_kernel_targets'] == boundary['frontier'], 'full kernel boundary')
    need(e['command_argv_template'] == execute_template, 'exact guarded execute template')
    need(all(e[k] is None for k in ('command_argv', 'new_request_sha256', 'new_preflight_sha256',
                                   'actual_runtime_environment_manifest_sha256', 'outer_lock', 'outer_shared_runner')), 'actual execute anchors/outer lock remain null')
    need(p['new_request_sha256'] is None and p['new_preflight_sha256'] is None and e['launchable'] is False and
         e['not_a_literal_command_until_both_anchors_are_actual'] is True, 'execute unlaunchable')
    env = dict(old_exe['expected_runtime_environment']); env.update(HOME=build+'/runtime-home', TMPDIR=build+'/runtime-tmp')
    need(e['expected_runtime_environment'] == env and len(env) == 12, 'exact private environment')
    need(e['outer_log'] == bootstrap+'main-prefix1713-execute-v2.log' and e['inner_evidence'] == build+'/evidence', 'fresh execution names')
    need(e['preparation_candidate'] == ref(pre_path), 'new preparation candidate binding')


verify_recipe(pre, exe)
mutations = []
def attack(label, edit):
    p, e, docs, rec = copy.deepcopy((pre, exe, documents, receipt))
    edit(p, e, docs, rec)
    try:
        verify_recipe(p, e, docs, rec)
    except (RuntimeError, KeyError, ValueError, TypeError) as error:
        mutations.append({'name': label, 'rejected': True, 'reason': str(error)})
    else:
        raise RuntimeError('static mutation unexpectedly accepted: ' + label)


attack('changed_origin_hash', lambda p,e,d,r:p['origin_spec'].update(sha256='0'*64))
attack('missing_runner_input', lambda p,e,d,r:p['runner_input_paths'].pop())
attack('duplicate_runner_input', lambda p,e,d,r:p['runner_input_paths'].append(p['runner_input_paths'][0]))
attack('wrong_external_tool_pin', lambda p,e,d,r:p['expected_input_sha256_except_self'].update({python:'0'*64}))
attack('missing_outer_control_output', lambda p,e,d,r:p['runner_expected_output_paths'].pop())
attack('producer_reverts_to_v2', lambda p,e,d,r:p['producer_command_argv'].__setitem__(5,str(BASE/'rocq_failed_main_prefix_v2.py')))
attack('optimized_outer_interpreter', lambda p,e,d,r:p['command_argv'].__setitem__(1,'-O'))
attack('old_build_path', lambda p,e,d,r:p.update(build=old_pre['build']))
attack('preparation_rss_increase', lambda p,e,d,r:p['outer_policy'].update(rss_cap_bytes=3*2**30))
attack('kernel_timeout_increase', lambda p,e,d,r:e['kernel_policy'].update(timeout_seconds=7200))
attack('kernel_target_subset', lambda p,e,d,r:e.update(whole_recursive_kernel_targets=['SourceParallelWorkerClaimAllocation']))
attack('fabricated_request_hash', lambda p,e,d,r:e.update(new_request_sha256='0'*64))
attack('fabricated_runtime_hash', lambda p,e,d,r:e.update(actual_runtime_environment_manifest_sha256='0'*64))
attack('execute_launchable', lambda p,e,d,r:e.update(launchable=True))
attack('outer_lock_added', lambda p,e,d,r:e.update(outer_lock=old_pre['shared_lock']))
attack('ambient_coqpath_added', lambda p,e,d,r:e['expected_runtime_environment'].update(COQPATH='/untrusted'))
attack('source_proof_acceptance_true', lambda p,e,d,r:p.update(proof_acceptance=True))
attack('predecessor_collected_zero', lambda p,e,d,r:d['outer-session-collection.json']['tool_result'].update(exit_code=0))
attack('predecessor_boolean_exit', lambda p,e,d,r:d['outer-session-collection.json']['tool_result'].update(exit_code=True))
attack('predecessor_fake_success_outputs', lambda p,e,d,r:r.update(outputs={}))
attack('predecessor_absence_raw_mismatch', lambda p,e,d,r:d['post-terminal-group-absence.json']['observations'][0].update(pgrp=r['leader']['pgrp']))
attack('predecessor_missing_scan_row', lambda p,e,d,r:d['post-terminal-group-absence.json']['observations'].pop())
attack('predecessor_missing_snapshot', lambda p,e,d,r:p['scheduling_predecessor']['diagnostic_snapshots'].pop(next(iter(snapshots))))
attack('later_job_collection_requirement_removed', lambda p,e,d,r:p['scheduling_predecessor'].update(any_later_serial_job_requires_its_own_terminal_collection_and_absence=False))
for path, digest in list(CHECKED.items()): raw(path, digest)
need(not OUT.exists(), 'fresh independent output required')
OUT.mkdir()
report = {'schema':'failed_main_prefix1713_v2_independent_static_recipe_checks',
          'recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
          'source_only':True,'baseline_passed':True,'mutations':mutations,
          'checked_files':CHECKED,'checked_input_count':len(CHECKED),
          'historical_external_inputs_not_read':external_deferred,
          'closed_modules':1713,'compiled_lineages':1444,'reused_lineages':269,'frontier':boundary['frontier'],
          'runner_inputs':46,'bounded_outputs':8,'raw_absence_rows':168,'diagnostic_snapshots':6,
          'guard_executed':False,'live_job_or_build_or_object_or_prefix_reads':False,
          'actual_path_checks':False,'actual_preparation':False,'actual_proof_tools_executed':False,
          'execution_authorization':False,'resource_admission':False,'usable_as_origin':False,
          'proof_acceptance':False,'full_port_complete':False}
with (OUT/'checks.json').open('x') as stream:json.dump(report,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({'baseline_passed':True,'mutation_rejections':len(mutations),'checked_input_count':len(CHECKED),
                  'proof_acceptance':False,'full_port_complete':False},sort_keys=True))
