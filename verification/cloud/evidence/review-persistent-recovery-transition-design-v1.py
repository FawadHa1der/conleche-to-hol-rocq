"""Independent retained-source and supplied-metadata model review only.

No live artifacts, original receipts, runtime providers, resource/process scan,
locks, archives, launcher dispatch or operational gate are accessed or created.
"""
from pathlib import Path
import ast
import contextlib
import copy
import datetime
import hashlib
import io
import json
import os
import stat
import sys

ROOT = Path('/workspace/conleche-to-hol-rocq')
C = ROOT / 'verification/cloud'
AUTHOR = C / 'evidence/persistent-string-promotion-recovery-transition-design-v1'
OUT = C / 'evidence/persistent-string-promotion-recovery-transition-independent-v1'
OUT.mkdir(exist_ok=False)
pins = {}
blocked = []
allowed_reads = {str(path) for path in AUTHOR.iterdir() if path.is_file()}
allowed_reads.update(str(C / name) for name in (
    'persistent-string-promotion-recovery-transition-design-v1.json',
    'PERSISTENT_STRING_PROMOTION_RECOVERY_TRANSITION_DESIGN_V1.md'))


def guard(event, args):
    if event == 'open':
        if not isinstance(args[0], (str, bytes, os.PathLike)):
            blocked.append({'event': event, 'path': '<file descriptor>'})
            raise RuntimeError('undeclared descriptor access')
        path = Path(os.fsdecode(args[0])).absolute()
        mode, flags = args[1] or '', args[2] if len(args) > 2 else 0
        write = any(x in mode for x in 'wax+') or flags & (os.O_WRONLY | os.O_RDWR | os.O_CREAT)
        if not (path.is_relative_to(OUT) if write else str(path) in allowed_reads):
            blocked.append({'event': event, 'path': str(path)})
            raise RuntimeError('outside declared retained-source review')
    if event.startswith(('subprocess.', 'socket.')) or event in ('os.system', 'os.fork', 'os.posix_spawn'):
        blocked.append({'event': event})
        raise RuntimeError('process/network forbidden')


sys.addaudithook(guard)


def read(path, expected=None, size=None):
    path = Path(path)
    assert path.is_relative_to(ROOT) and path.resolve() == path
    assert str(path) in allowed_reads
    before = path.lstat()
    assert stat.S_ISREG(before.st_mode)
    raw = path.read_bytes()
    signature = lambda s: (s.st_dev, s.st_ino, s.st_mode, s.st_nlink, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    assert signature(before) == signature(path.lstat())
    sha = hashlib.sha256(raw).hexdigest()
    assert expected is None or sha == expected, str(path)
    assert size is None or len(raw) == size, str(path)
    pins[str(path)] = {'bytes': len(raw), 'sha256': sha}
    return raw


def doc(path, expected=None):
    return json.loads(read(path, expected))


def save(name, value):
    with (OUT / name).open('x') as file:
        json.dump(value, file, sort_keys=True, indent=2, allow_nan=False)
        file.write('\n')


report = doc(C / 'persistent-string-promotion-recovery-transition-design-v1.json',
    'd96375f6f54f66fbe0c4eda9d830355d1654a355e939b3ebc656ee02b572db50')
manifest = doc(AUTHOR / 'manifest.json',
    'bd255b3a2797240498b0459ede9229fc4e473ae315c3344896711532a76dcdaf')
doc(AUTHOR / 'freeze.json', '8919cb0a3b97b72185d01af1a1c5b610950346b4a696eeeca292183e2035aa1b')
for path, record in manifest['files'].items():
    assert str(Path(path)) in allowed_reads
    if isinstance(record, str):
        read(path, record)
    else:
        read(path, record['sha256'], record.get('bytes'))
input_pins = doc(AUTHOR / 'source-input-pins.json')['checked_inputs']
assert len(input_pins) == 24
for path in input_pins:
    p = Path(path)
    assert p.is_relative_to(ROOT) and p.resolve() == p
    assert p.suffix in ('.py', '.json', '.md', '.v')
    allowed_reads.add(str(p))
for path, sha in input_pins.items():
    read(path, sha)

candidate = doc(AUTHOR / 'inert-candidate.json')
assert len(candidate['actual_bindings']) == 18 and all(v is None for v in candidate['actual_bindings'].values())
for key in ('direct_tool_terminal_collected', 'parent_exit_reobserved', 'failed_output_reuse_allowed',
            'actual_gate_created', 'actual_job_started', 'ready', 'launchable',
            'compilation_authorized', 'execution_authorization', 'proof_acceptance', 'full_port_complete'):
    assert candidate[key] is False
assert candidate['recovery_scope'] == 'independent_read_only_completed_auditor_only'

# Independently compare retained metadata, without following any original path
# descriptor or invoking the historical validators.
recovery = doc(C / 'evidence/hol-remaining100-reconnect-v1/root-recovered-session.json')
metadata = doc(C / 'evidence/hol-remaining100-reconnect-v1/root-metadata-observation.json')
lower = doc(C / 'evidence/hol-remaining100-actual-launch-v6/root-known-command-lower-bound-v1.json')
absence = doc(C / 'evidence/hol-remaining100-reconnect-v1/fresh-root-absence.json')
recipe = doc(C / 'persistent-string-promotion-launch-candidate-v4.json')
outer = doc(C / 'persistent-string-promotion-launcher-candidate-v6.json')
rows = metadata['ordered_command_receipts']
assert type(recovery['session_id']) is int and recovery['session_id'] == 42729
assert recovery['direct_tool_terminal_collected'] is False and recovery['parent_exit_reobserved'] is False
assert recovery['admission_scope'] == candidate['recovery_scope']
assert len(rows) == len({r['path'] for r in rows}) == len({r['leader']['pid'] for r in rows}) == 106
assert recovery['receipt_refs'] == [{'path': r['path'], 'sha256': r['sha256']} for r in rows]
for row in rows:
    assert set(row) == {'command', 'exit_code', 'finished_utc', 'label', 'leader', 'path', 'sha256', 'started_utc', 'status'}
    assert type(row['exit_code']) is int and row['exit_code'] == 0
    assert row['status'] == 'command_passed_not_proof_accepted'
    assert type(row['command']) is list and row['command'] and all(type(x) is str for x in row['command'])
    assert type(row['label']) is str and row['label']
    assert len(row['sha256']) == 64 and all(c in '0123456789abcdef' for c in row['sha256'])
    for name in ('pid', 'pgrp', 'ppid', 'start_ticks'):
        assert type(row['leader'][name]) is int and row['leader'][name] > 0
    assert row['leader']['pid'] == row['leader']['pgrp']
    assert datetime.datetime.fromisoformat(row['started_utc']) <= datetime.datetime.fromisoformat(row['finished_utc'])
assert len(lower['command_receipts']) == 8
for known in lower['command_receipts']:
    matched = [row for row in rows if row['path'] == known['path']]
    assert len(matched) == 1
    assert all(json.dumps(matched[0][key], sort_keys=True) == json.dumps(value, sort_keys=True) for key, value in known.items())
recovered = {row['leader']['pid']: row['leader'] for row in rows}
baseline = outer['predecessors']['preservation2664']['leaders']
assert len(baseline) == len({row['pid'] for row in baseline}) == 124
expected_leaders = {row['pid']: row for row in baseline}
assert not (set(expected_leaders) & set(recovered))
expected_leaders.update(recovered)
assert len(absence['leaders']) == len(expected_leaders) == 230
assert {row['pid']: row for row in absence['leaders']} == expected_leaders
assert len(recovery['all_known_launcher_pids']) == 8
assert recovery['all_known_launcher_pids'] == absence['all_known_launcher_pids'] == candidate['known_old_control_pids']
assert absence['known_producer_pid'] in recovery['all_known_launcher_pids']
assert metadata['producer_result'] == recovery['producer_result']
assert metadata['producer_ledger'] == recovery['producer_ledger']
assert (recipe['source_modules'], recipe['import_edges'], len(recipe['targets']), recipe['expected_reuse'], recipe['expected_compile']) == (694, 6675, 8, 577, 117)
assert len(recipe['fresh_compile_in_order']) == len(set(recipe['fresh_compile_in_order'])) == 117
assert json.dumps(recipe['resource_contract'], sort_keys=True) == json.dumps(outer['resource_contract'], sort_keys=True)
assert (outer['minimum_headroom_bytes'], outer['minimum_free_disk_bytes']) == (11 * 2**30, 4 * 2**30)
resource = recipe['resource_contract']
for key, cap, seconds in (('baseline_compile_policy', 4, 300), ('dependency_policy', 1, 120), ('recursive_kernel_policy', 4, 3600)):
    assert resource[key]['rss_cap_bytes'] == cap * 2**30 and resource[key]['timeout_seconds'] == seconds
    assert resource[key]['reserve_bytes'] == 7 * 2**30 and resource[key]['sampling_seconds'] == 0.1
assert resource['exact_source_exception']['rss_cap_bytes'] == 512 * 2**20
assert len(resource['linux_pending_source_exceptions']) == 6
fresh = recipe['fresh_compile_policy']
assert fresh['baseline_modules'] == 114 and fresh['exact_source_exception_modules'] == 3
assert sorted(fresh['exceptions']) == candidate['exact_selected_exceptions']
for item in fresh['exceptions'].values():
    assert item['policy']['rss_cap_bytes'] == 2**30 and item['policy']['timeout_seconds'] == 45
    assert item['policy']['reserve_bytes'] == 7 * 2**30 and item['policy']['sampling_seconds'] == 0.1
assert recovery['proof_acceptance'] is False and recipe['execution_authorization'] is False

contract = doc(AUTHOR / 'unchanged-function-ast-contract.json')
function_counts = {}
for relative, excluded in (
    ('evidence/launch-persistent-string-promotion-actual-v6.py', {'root_scheduling_gate', 'main'}),
    ('evidence/run-persistent-string-promotion-guard-v6.py', {'main'}),
):
    tree = ast.parse(read(C / relative))
    actual = {node.name: hashlib.sha256(ast.dump(node, include_attributes=False).encode()).hexdigest()
              for node in tree.body if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name not in excluded}
    assert actual == contract['function_ast_sha256'][relative]
    function_counts[relative] = len(actual)
spans = []
for span in doc(AUTHOR / 'source-spans.json')['spans']:
    raw = read(span['path'], span['sha256'])
    tree = ast.parse(raw)
    node = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == span['function'])
    assert (node.lineno, node.end_lineno) == (span['first_line'], span['last_line'])
    excerpt = b''.join(raw.splitlines(keepends=True)[node.lineno - 1:node.end_lineno])
    spans.append(dict(span, excerpt=excerpt.decode(), excerpt_sha256=hashlib.sha256(excerpt).hexdigest()))
save('source-spans-checked.json', {'spans': spans, 'function_AST_counts': function_counts,
    'future_V7_dispatch_not_implemented_or_verified': True, 'full_port_complete': False})
save('retained-metadata-checks.json', {
    'all24_source_inputs_rehashed': True, 'all18_actual_anchors_null': True,
    'all106_ordered_rows_checked': True, 'known8_exact_typed_subset': True,
    'historical124_exact_V6_baseline': True, 'recovered106_plus_baseline124_exact230': True,
    'all8_control_PIDs_and_old_producer_retained': True, 'result_ledger_descriptors_match': True,
    'lost42729_terminal_not_fabricated': True, 'unchanged_recipe': [694, 6675, 8, 577, 117],
    'full_resource_contract_unchanged': True, 'selected3_exceptions_not_historical7_pool': True,
    'actual_original_descriptors_followed': False, 'actual_auditor_report_verified': False,
    'actual_fresh_absence_established': False, 'proof_acceptance': False, 'full_port_complete': False})

# Exact frozen author tests, captured in memory; never invoke its output-writing
# runner, source preparation, guard or launcher.
test_path = AUTHOR / 'test_transition_model.py'
test_source = read(test_path, '9ba99bfdea490f0cd6b8ac8862d4517f2b79b3127f2b89e969ac75216b7d5a61')
namespace = {'__name__': 'independent_replayed_pure_tests', '__file__': str(test_path)}
capture = io.StringIO()
with contextlib.redirect_stdout(capture):
    exec(compile(test_source, str(test_path), 'exec'), namespace)
author_result = json.loads(capture.getvalue())
assert author_result == doc(AUTHOR / 'synthetic-test-results-v2.json')
assert author_result['positives'] == 3 and author_result['negatives'] == 76
save('author-pure-replay.json', author_result)

validate, fixture, rebuild, job, ref, stamp = [namespace[key] for key in ('validate', 'fixture', 'rebuild', 'job', 'ref', 'stamp')]
checks = []
def case(name, mutate=lambda a, b: None, setup=lambda a, b: None, expected='refused', expected_groups=None):
    authority, boundary = fixture()
    setup(authority, boundary)
    mutate(authority, boundary)
    try:
        result = validate(authority, boundary)
    except (ValueError, KeyError, TypeError, AttributeError) as error:
        assert expected == 'refused', (name, str(error))
        checks.append({'name': name, 'expected': expected, 'passed': True, 'refusal': type(error).__name__})
        return
    assert expected != 'refused', name
    assert result['status'] == 'transition_consistent_not_authorized'
    assert all(result[key] is False for key in ('compilation_authorized', 'proof_acceptance', 'full_port_complete'))
    assert expected_groups is None or result['recorded_group_count'] == expected_groups
    checks.append({'name': name, 'expected': expected, 'passed': True, 'group_count': result['recorded_group_count']})

def paths(value, prefix=()):
    if type(value) is dict:
        for key, item in value.items():
            yield from paths(item, prefix + (key,))
    elif type(value) is list:
        for key, item in enumerate(value):
            yield from paths(item, prefix + (key,))
    else:
        yield prefix, value

def change(value, path, replacement):
    for key in path[:-1]:
        value = value[key]
    value[path[-1]] = replacement

base_authority, base_boundary = fixture()
for path, value in paths(base_boundary):
    if type(value) is bool:
        case('Boolean numeric alias: ' + '.'.join(map(str, path)),
             lambda a, b, path=path, value=value: change(b, path, int(value)))
for field in ('session_id', 'collected_exit', 'outcome_exit', 'command_count'):
    value = base_boundary['auditor_job'][field]
    case('float audit integer: ' + field, lambda a, b, field=field, value=value: b['auditor_job'].update({field: float(value)}))
for field in ('new_command_count', 'exact_closed_exports', 'prospective_math_prefix_replayed'):
    value = base_boundary['audit_verification'][field]
    case('float report count: ' + field, lambda a, b, field=field, value=value: b['audit_verification'].update({field: float(value)}))
for field in ('pid', 'pgrp', 'ppid', 'starttime'):
    case('Boolean leader integer: ' + field, lambda a, b, field=field: b['auditor_job']['leaders'][0].update({field: True}))
for field in base_boundary:
    case('missing boundary field: ' + field, lambda a, b, field=field: b.pop(field))
for field in ('command', 'exit_code', 'status', 'label', 'started_utc', 'finished_utc', 'sha256'):
    replacement = {'command': ['substituted'], 'exit_code': 1, 'status': 'other', 'label': 'other',
                   'started_utc': stamp(0), 'finished_utc': stamp(3), 'sha256': '0' * 64}[field]
    case('immutable recovered row field: ' + field,
         lambda a, b, field=field, replacement=replacement: b['recovered_receipts'][99].update({field: replacement}))
for sid in (2664, 42729):
    case('old session cannot be new auditor: ' + str(sid), lambda a, b, sid=sid: b['auditor_job'].update(session_id=sid))
case('new report recipe field cannot add unknown selector', lambda a, b: b['audit_verification']['recipe'].update(extra='x'))
case('full report descriptor cannot use relative path', lambda a, b: b['audit_verification']['report'].update(path='relative'))
case('full report descriptor cannot use uppercase digest', lambda a, b: b['audit_verification']['report'].update(sha256='A' * 64))
case('full report descriptor cannot add field', lambda a, b: b['audit_verification']['report'].update(extra='x'))
case('known control PID still observed despite leader absence', lambda a, b: b['fresh_absence'].update(observed_pids=[1, b['auditor_job']['launcher_pids'][0]]))
case('reused baseline PID in new job', lambda a, b: b['auditor_job'].update(leaders=[copy.deepcopy(a['baseline_leaders'][0])]))
case('reused recovered PID in new job', lambda a, b: b['auditor_job'].update(leaders=[copy.deepcopy(b['recovered_receipts'][0]['leader'])]))
case('auditor receipt path reuses recovered path', lambda a, b: b['auditor_job']['receipt_refs'][0].update(path=b['recovered_receipts'][0]['path']))
case('report receipt vector extra item', lambda a, b: b['audit_verification']['all_new_receipt_hashes'].append('0' * 64))
case('report receipt vector tuple', lambda a, b: b['audit_verification'].update(all_new_receipt_hashes=tuple(b['audit_verification']['all_new_receipt_hashes'])))
case('boundary observation before scan finish', lambda a, b: b.update(recorded_utc=stamp(90)))
case('naive boundary timestamp', lambda a, b: b.update(recorded_utc='2040-01-01T00:01:40'))
case('extra fresh-absence field', lambda a, b: b['fresh_absence'].update(raw_stat='unverified'))
case('fresh-absence scan PID Boolean', lambda a, b: b['fresh_absence'].update(observed_pids=[True]))

with_success = namespace['with_success']
with_failure = namespace['with_failure_preserved']
for field in ('whole_generation_preserved', 'independently_verified', 'usable_as_origin'):
    original = field != 'usable_as_origin'
    case('preservation Boolean alias: ' + field,
         lambda a, b, field=field, original=original: b['later_jobs'][0]['preservation'].update({field: int(original)}), with_failure)
for replacement, label in (([50002, 50002], 'duplicate'), ([50000], 'audit session'), ([50001], 'self session'), ([True], 'Boolean')):
    case('invalid preservation linkage: ' + label,
         lambda a, b, replacement=replacement: b['later_jobs'][0]['preservation'].update(preserved_by_sessions=replacement), with_failure)
case('preservation verification before archive collection', lambda a, b: b['later_jobs'][0]['preservation'].update(verified_utc=stamp(41)), with_failure)
case('preservation verification beyond root boundary', lambda a, b: b['later_jobs'][0]['preservation'].update(verified_utc=stamp(101)), with_failure)
case('preservation job uncollected', lambda a, b: b['later_jobs'][1].update(collection_complete=False), with_failure)
case('unlisted preservation command receipt', lambda a, b: b['later_jobs'][1].update(command_count=2), with_failure)
case('later success starts before root audit disposition', lambda a, b: b['later_jobs'][0].update(started_utc=stamp(24)), with_success)
case('later recovered lane forbidden', lambda a, b: b['later_jobs'][0].update(collection_method='recovered-persisted-outcome'), with_success)
case('later zero-command success forbidden', lambda a, b: b['later_jobs'][0].update(command_count=0, receipt_refs=[], leaders=[]), with_success)
case('later zero-command failure forbidden', lambda a, b: b['later_jobs'][0].update(command_count=0, receipt_refs=[], leaders=[]), with_failure)
case('two jobs cannot reuse group identity', lambda a, b: b['later_jobs'][0].update(leaders=copy.deepcopy(b['auditor_job']['leaders'])), with_success)
case('later job numeric flags forbidden', lambda a, b: b['later_jobs'][0].update(output_matches_outcome=1), with_success)
case('unknown future output schema field not an implemented parser', lambda a, b: b['auditor_job'].update(raw_tool_output='runner transcript\n{}'))

def multi_command(authority, boundary):
    later = job(50001, 4001, 30)
    later['command_count'] = 2
    later['receipt_refs'].append(ref('second-command'))
    later['leaders'].append(namespace['leader'](4002))
    boundary['later_jobs'] = [later]
    rebuild(authority, boundary)

def two_preserved(authority, boundary):
    first, second = job(50001, 4001, 30, fail=True), job(50002, 4002, 40, fail=True)
    archive = job(50003, 4003, 50, 'whole_failed_generation_preservation')
    for index, failed in enumerate((first, second)):
        failed['preservation'] = dict(record=ref('preserved-generation-' + str(index)), whole_generation_preserved=True,
            independently_verified=True, usable_as_origin=False, verified_utc=stamp(60), preserved_by_sessions=[50003])
    boundary['later_jobs'] = [first, second, archive]
    rebuild(authority, boundary)

case('two later commands both count in exact union', setup=multi_command, expected='consistent_not_authorized', expected_groups=233)
case('one collected preservation job covers two independently verified whole generations', setup=two_preserved,
     expected='consistent_not_authorized', expected_groups=234)
case('unlinked second failed generation refuses', lambda a, b: b['later_jobs'][1].update(preservation=None), two_preserved)
case('second command leader omission refuses', lambda a, b: b['all_leaders'].pop(), multi_command)

# Positive limitation witnesses: the proposal deliberately assumes authentication.
# These cannot be promoted into operational validation or accepted actual records.
case('limit witness: lexical descriptor normalization is outside model',
     lambda a, b: b['audit_verification']['report'].update(path='/synthetic-only/../unopened-report'),
     expected='authenticated_input_assumption_only')
case('limit witness: report/reviewer/root descriptor independence is assumed',
     lambda a, b: b['audit_verification'].update(report=ref('same-fiction'), independent_review=ref('same-fiction'), root_disposition=ref('same-fiction')),
     expected='authenticated_input_assumption_only')
assert all(check['passed'] for check in checks)
save('independent-pure-tests.json', {
    'schema': 'persistent_recovery_transition_independent_pure_tests_v1',
    'cases': checks, 'total': len(checks), 'passed': len(checks),
    'refusals': sum(c['expected'] == 'refused' for c in checks),
    'consistent_positive_cases': sum(c['expected'] == 'consistent_not_authorized' for c in checks),
    'explicit_authentication_limit_witnesses': sum(c['expected'] == 'authenticated_input_assumption_only' for c in checks),
    'actual_terminal_envelope_compatibility_established': False,
    'actual_gate_created': False, 'compilation_authorized': False,
    'proof_acceptance': False, 'full_port_complete': False})
for path, record in list(pins.items()):
    read(path, record['sha256'], record['bytes'])
assert not blocked
save('checked-inputs.json', {'schema': 'persistent_recovery_transition_independent_source_pins_v1',
    'files': pins, 'count': len(pins), 'prohibited_access_attempts': blocked,
    'actual_original_descriptors_followed': False, 'actual_gate_created': False,
    'compilation_authorized': False, 'proof_acceptance': False, 'full_port_complete': False})
print(json.dumps({'author_cases': 79, 'independent_cases': len(checks), 'checked_repository_files': len(pins),
                  'V6_function_AST_counts': function_counts, 'all18_actual_anchors_null': True,
                  'actual_gate_created': False, 'compilation_authorized': False, 'full_port_complete': False}), flush=True)
