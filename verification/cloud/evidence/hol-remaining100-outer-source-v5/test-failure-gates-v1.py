"""Pure AST predicates and fake /proc; all source records are repository copies.

The fake Snapshot deliberately bypasses immutable digest rejection to exercise
the semantic guards even when a record is changed. No launcher import/preflight,
real process, native build/prefix/object read, proof tool or lock is permitted.
"""
import ast
import copy
import datetime
import hashlib
import json
import math
import re
from pathlib import Path
from types import SimpleNamespace

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = C / 'evidence/hol-remaining100-outer-source-v4'
P = C / 'evidence/launch-hol-remaining100-actual-v5.py'
OLD = C / 'evidence/launch-hol-remaining100-actual-v4.py'
PLAN = C / 'remaining100-outer-launch-candidate-v5.json'
OUT = C / 'evidence/hol-remaining100-outer-source-v5'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
plan = read(PLAN)
native = plan['predecessors']['native']
promotion = plan['predecessors']['promotion694']
tree = ast.parse(P.read_text())
oldtree = ast.parse(OLD.read_text())
selected = {'require', 'integer', 'utc', 'timestamp', 'collected', 'terminal_receipt',
            'failed_native', 'failed_promotion', 'predecessors', 'scan_groups', 'parse_proc_stat'}
nodes = [n for n in tree.body if (isinstance(n, ast.FunctionDef) and n.name in selected) or (isinstance(n, ast.ClassDef) and n.name == 'GroupScanRefusal')]
snap = ast.parse((C / 'hol_remaining100_snapshot_v2.py').read_text())
nodes += [n for n in snap.body if isinstance(n, ast.FunctionDef) and n.name in ('same_json', 'strict_json_loads')]
ns = dict(datetime=datetime, json=json, math=math, re=re, Path=Path,
          ROOT=C.parent.parent, contract=SimpleNamespace(RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'))
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(P), 'exec'), ns)
records = {}
source = C / 'evidence/native-conagua-default-failure-v1'
for path, digest in native['failure_control_sha256'].items():
    local = Path(path) if str(path).startswith(str(C)) else source / Path(path).name
    assert str(local).startswith(str(C))
    assert sha(local) == digest, str(local)
    if path.endswith('.json'): records[path] = read(local)
for path, digest in promotion['failure_control_sha256'].items():
    if path == promotion['outer_log']: continue  # Only descriptor used now; root-preserved hash.
    local = Path(path) if str(path).startswith(str(C)) else E / 'source694/generation' / Path(path).relative_to(promotion['build'])
    assert str(local).startswith(str(C))
    assert sha(local) == digest, str(local)
    if path.endswith('.json'): records[path] = read(local)

class FakeSnapshot:
    def __init__(self, rows=None):
        self.rows = copy.deepcopy(records if rows is None else rows)
        self.files = []
        self.json_pins = []
    def file(self, path, expected=None):
        self.files.append((str(path), expected))
    def json(self, path, expected=None):
        self.json_pins.append((str(path), expected))
        return copy.deepcopy(self.rows[str(path)])
    def bind(self, path):
        path = str(path)
        if path in native['command_inputs_sha256']:
            digest = native['command_inputs_sha256'][path]
            candidates = [key for key, value in self.rows[native['receipt_path']]['inputs'].items() if value == digest]
            assert len(candidates) == 1
            return Path(path), Path(candidates[0])
        return Path(path), Path(path)

baselines = {}
for label, function, gate in (('native', 'failed_native', native), ('promotion694', 'failed_promotion', promotion)):
    baseline = FakeSnapshot()
    baselines[label] = ns[function](baseline, gate)
    assert baseline.files[:len(gate['failure_control_sha256'])] == list(gate['failure_control_sha256'].items())
    for path, expected in baseline.json_pins:
        assert expected == gate['failure_control_sha256'][path], path
combined = ns['predecessors'](FakeSnapshot(), plan)
assert len(combined['native']['leaders']) == 1 and len(combined['promotion694']['leaders']) == 37
assert all(row['proof_acceptance'] is False for row in combined.values())
cases = []

def reject(label, function, gate, record_path, keys, replacement, synchronize_output=False):
    data = copy.deepcopy(records)
    target = data[record_path]
    for key in keys[:-1]: target = target[key]
    target[keys[-1]] = replacement
    if synchronize_output:
        data[gate['collection_path']]['tool_result']['output'] = json.dumps(data[gate['outcome_path']])
    try: ns[function](FakeSnapshot(data), gate)
    except (ValueError, KeyError, TypeError):
        cases.append({'case': label, 'rejected': True})
        return
    raise RuntimeError('counterexample accepted: ' + label)

cp, op, rp = native['collection_path'], native['outcome_path'], native['receipt_path']
ip = str(Path(rp).with_name('request.json'))
pp, ap, dp = native['phase_path'], native['recorded_absence_path'], native['failure_diagnosis_path']
native_cases = [
    ('native-success-collection', cp, ['tool_result', 'exit_code'], 0),
    ('native-bool-exit', cp, ['tool_result', 'exit_code'], True),
    ('wrong-native-collected-session', cp, ['session_id'], 2971),
    ('native-collection-output-mismatch', cp, ['tool_result', 'output'], '{}'),
    ('native-receipt-success', rp, ['exit_code'], 0),
    ('native-receipt-bool-schema', rp, ['schema'], True),
    ('native-receipt-resource-stop', rp, ['status'], 'resource_stopped'),
    ('native-receipt-unexpected-outputs', rp, ['outputs'], {}),
    ('native-request-policy-coercion', ip, ['policy', 'rss_cap_bytes'], float(16 * 1024**3)),
    ('native-request-command-mismatch', ip, ['command'], ['fake']),
    ('native-phase-success', pp, ['status'], 'passed'),
    ('wrong-native-phase-error', pp, ['error'], 'other'),
    ('native-build-failed', pp, ['commands', 0, 'exit_code'], 1),
    ('native-freshness-bool', pp, ['commands', 1, 'exit_code'], False),
    ('native-phase-log-hash-mismatch', pp, ['commands', 0, 'log_sha256'], '0' * 64),
    ('native-diagnosis-accepted', dp, ['build_integrity_accepted'], True),
    ('native-diagnosis-wrong-admissions', dp, ['admitted_declarations'], []),
    ('native-absence-wrong-receipt', ap, ['receipt', 'sha256'], '0' * 64),
    ('native-absence-live-member', ap, ['members'], [{}]),
    ('native-absence-error', ap, ['errors'], [{}]),
    ('native-absence-incomplete', ap, ['observations'], records[ap]['observations'][:-1]),
    ('native-absence-hidden-member', ap, ['observations', 0, 'pgrp'], 159566),
    ('native-absence-before-finish', ap, ['started_utc'], '2026-12-04T01:00:00+00:00'),
    ('native-proof-acceptance', pp, ['proof_acceptance'], True),
]
for args in native_cases: reject(args[0], 'failed_native', native, *args[1:])

cp, op = promotion['collection_path'], promotion['outcome_path']
qp, zp = promotion['request_path'], promotion['result_path']
rp = promotion['failed_command_reference']['receipt']
ip = str(Path(rp).with_name('request.json'))
ap, dp = promotion['recorded_absence_path'], promotion['failure_diagnosis_path']
first = records[zp]['commands'][0]['receipt']
promotion_cases = [
    ('694-success-collection', cp, ['tool_result', 'exit_code'], 0),
    ('694-bool-exit', cp, ['tool_result', 'exit_code'], True),
    ('694-wrong-collected-session', cp, ['session_id'], 58411),
    ('694-collection-output-mismatch', cp, ['tool_result', 'output'], '{}'),
    ('694-original-request-changed', qp, ['compile_rss_gib'], 8),
    ('694-result-success', zp, ['status'], 'passed'),
    ('694-result-driver-changed', zp, ['driver_sha256'], '0' * 64),
    ('694-result-unknown-resource-contract', zp, ['resource_contract'], {}),
    ('694-result-wrong-partial-certificate', zp, ['partial_certificate_sha256'], '0' * 64),
    ('694-result-kernel-claim', zp, ['recursive_kernel_checked'], True),
    ('694-result-kernel-receipt', zp, ['kernel_receipt'], {}),
    ('694-result-kernel-assumptions', zp, ['assumption_categories'], {}),
    ('694-result-short-command-list', zp, ['commands'], records[zp]['commands'][:-1]),
    ('694-result-kernel-label', zp, ['commands', 0, 'label'], 'recursive_kernel'),
    ('694-result-wrong-failed-reference', zp, ['commands', -1, 'receipt_sha256'], '0' * 64),
    ('694-receipt-success', rp, ['exit_code'], 0),
    ('694-receipt-bool-schema', rp, ['schema'], True),
    ('694-receipt-resource-stop', rp, ['status'], 'resource_stopped'),
    ('694-receipt-stop-action', rp, ['stop_action'], {}),
    ('694-receipt-unexpected-output', rp, ['outputs'], {}),
    ('694-receipt-wrong-source', rp, ['inputs', promotion['failed_source']['staged_path']], '0' * 64),
    ('694-receipt-wrong-request', rp, ['inputs', qp], '0' * 64),
    ('694-receipt-policy-coercion', rp, ['policy', 'rss_cap_bytes'], float(4 * 1024**3)),
    ('694-receipt-policy-expanded', rp, ['policy', 'rss_cap_bytes'], 8 * 1024**3),
    ('694-receipt-wrong-command', rp, ['command'], ['fake']),
    ('694-initial-policy-coercion', ip, ['policy', 'timeout_seconds'], 300.0),
    ('694-initial-already-started', ip, ['status'], 'running'),
    ('694-diagnosis-usable-origin', dp, ['usable_as_origin'], True),
    ('694-diagnosis-kernel', dp, ['kernel_executed'], True),
    ('694-diagnosis-no-whole-archive', dp, ['whole_generation_preserved'], False),
    ('694-diagnosis-wrong-count', dp, ['successful_markers'], 612),
    ('694-diagnosis-old-source-mismatch', dp, ['source_before_sha256'], '0' * 64),
    ('694-diagnosis-terminal-pin-mismatch', dp, ['pins', qp], '0' * 64),
    ('694-absence-missing-earlier-group', ap, ['leaders'], records[ap]['leaders'][1:]),
    ('694-absence-reordered-receipts', ap, ['leaders'], list(reversed(records[ap]['leaders']))),
    ('694-absence-fake-earlier-leader', ap, ['leaders', 0, 'leader', 'start_ticks'], 1),
    ('694-earlier-receipt-failed', first, ['exit_code'], 1),
    ('694-earlier-receipt-acceptance', first, ['proof_acceptance'], True),
    ('694-absence-live-member', ap, ['members'], [{}]),
    ('694-absence-observation-error', ap, ['errors'], [{}]),
    ('694-absence-disappeared-entry', ap, ['disappeared'], [123]),
    ('694-absence-short-observations', ap, ['observations'], records[ap]['observations'][:-1]),
    ('694-absence-hidden-earlier-group', ap, ['observations', 0, 'pgrp'], records[ap]['leaders'][0]['leader']['pgrp']),
    ('694-absence-before-finish', ap, ['started_utc'], '2026-12-04T01:00:00+00:00'),
    ('694-proof-acceptance', zp, ['proof_acceptance'], True),
]
for args in promotion_cases: reject(args[0], 'failed_promotion', promotion, *args[1:])
reject('694-synchronized-wrong-outcome-exit', 'failed_promotion', promotion, op, ['outer_exit_code'], 0, True)
reject('694-synchronized-wrong-outcome-request', 'failed_promotion', promotion, op, ['expected_request_sha256'], '0' * 64, True)

# Native failure alone never satisfies the second collected failure gate.
only_native = {p: row for p, row in records.items() if p in native['failure_control_sha256']}
try: ns['predecessors'](FakeSnapshot(only_native), plan)
except KeyError:
    cases.append({'case': 'native-alone-does-not-bypass-694-terminal', 'rejected': True})
else: raise RuntimeError('694 gate bypassed')

# Evaluate the actual preflight argument expression with fake predecessor data.
functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
old_functions = {n.name: n for n in oldtree.body if isinstance(n, ast.FunctionDef)}
group_call = [n for n in ast.walk(functions['preflight']) if isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id == 'scan_groups']
assert len(group_call) == 1
leaders = eval(compile(ast.Expression(group_call[0].args[0]), '<fake-predecessor-expression>', 'eval'), {'previous': combined})
assert len(leaders) == 38
assert {row['pgrp'] for row in leaders} == {row['leader']['pgrp'] for row in records[ap]['leaders']} | {records[native['receipt_path']]['leader']['pgrp']}

class FakeEntry:
    def __init__(self, pid, group, malformed=False):
        self.name = str(pid)
        fields = ['S', '1', str(group), '1'] + ['0'] * 46
        fields[19] = '123'
        self.raw = 'malformed' if malformed else f'{pid} (fixture process) ' + ' '.join(fields) + '\n'
    def __truediv__(self, key):
        assert key == 'stat'; return self
    def read_text(self): return self.raw
class FakeProc:
    def __init__(self, rows): self.rows = rows
    def iterdir(self): return iter(self.rows)

assert ns['scan_groups'](leaders, FakeProc([FakeEntry(100, 100)]))['members'] == []
for label, entries in [('live-earliest-694-group', [FakeEntry(100, leaders[1]['pgrp'])]),
                       ('live-final-694-group', [FakeEntry(100, leaders[-1]['pgrp'])]),
                       ('live-native-group', [FakeEntry(100, leaders[0]['pgrp'])]),
                       ('live-incomplete-proc-stat', [FakeEntry(100, 100, True)])]:
    try: ns['scan_groups'](leaders, FakeProc(entries))
    except ValueError: cases.append({'case': label, 'rejected': True})
    else: raise RuntimeError('live absence counterexample accepted: ' + label)

# The exact predecessor gates remain unchanged; only fresh scan/reporting changes.
for name in ('optimization_guard', 'require', 'integer', 'utc', 'timestamp', 'fresh', 'save',
             'collected', 'terminal_receipt', 'failed_native', 'failed_promotion', 'predecessors'):
    assert ast.dump(old_functions[name], include_attributes=False) == ast.dump(functions[name], include_attributes=False), name
actual_preflight = ast.get_source_segment(P.read_text(), functions['preflight']).replace('_v5', '_v4')
assert ast.dump(ast.parse(actual_preflight), include_attributes=False) == ast.dump(ast.parse(ast.get_source_segment(OLD.read_text(), old_functions['preflight'])), include_attributes=False)
# Main differs only by version labels, named exception capture and retained scan report.
normalized_main = ast.parse(ast.get_source_segment(P.read_text(), functions['main']).replace('_v5', '_v4'))
handlers = [n for n in ast.walk(normalized_main) if isinstance(n, ast.ExceptHandler)]
assert len(handlers) == 1 and handlers[0].name == 'error'
handlers[0].name = None
removed = 0
for node in ast.walk(normalized_main):
    if isinstance(node, ast.Dict):
        positions = [i for i, key in enumerate(node.keys) if isinstance(key, ast.Constant) and key.value == 'prior_group_scan']
        for i in reversed(positions):
            node.keys.pop(i); node.values.pop(i); removed += 1
assert removed == 1
assert ast.dump(normalized_main, include_attributes=False) == ast.dump(ast.parse(ast.get_source_segment(OLD.read_text(), old_functions['main'])), include_attributes=False)
oldplan = read(C / 'remaining100-outer-launch-candidate-v4.json')
for key in ('argv', 'build_dir', 'evidence_dir', 'outer_log', 'producer_plan_sha256', 'root_review',
            'interpreter_observation_sha256', 'python', 'resource_policy'):
    assert ns['same_json'](oldplan[key], plan[key]), key
assert ns['same_json'](oldplan['predecessors']['native'], native)
assert ns['same_json'](oldplan['predecessors'], plan['predecessors'])
assert promotion['actual_kernel_receipt_sha256'] is None and promotion['kernel_argv'] is None
assert all(not path.endswith(('.v', '.vo', '.olean')) for path in promotion['failure_control_sha256'])
assert promotion['failed_source']['working_tree_source_rehash_required'] is False
assert all(plan[key] is False for key in ('authorized', 'ready', 'actual_job_started', 'actual_preflight_observed', 'proof_acceptance', 'full_port_complete'))
# Focused fresh scan corrections, including original review counterexamples.
class CustomEntry:
    def __init__(self, name='100', raw=None, error=None):
        self.name, self.raw, self.error = name, raw, error
    def __truediv__(self, key):
        assert key == 'stat'; return self
    def read_text(self):
        if self.error: raise self.error
        return self.raw

def stat_text(pid='100', state='S', group='100', start='123', comm='fixture process', count=50):
    fields = [state, '1', group, '1'] + ['0'] * 46
    fields[19] = start
    return pid + ' (' + comm + ') ' + ' '.join(fields[:count]) + '\n'

correction_cases = []
retained_refusals = []
for label, rows in [
    ('disappeared-file-not-found', [CustomEntry(error=FileNotFoundError('synthetic'))]),
    ('disappeared-process-lookup', [CustomEntry(error=ProcessLookupError('synthetic'))]),
    ('raw-pid-mismatch', [CustomEntry(raw=stat_text(pid='999'))]),
    ('raw-header-nonnumeric', [CustomEntry(raw=stat_text(pid='bad'))]),
    ('raw-state-unknown', [CustomEntry(raw=stat_text(state='UNKNOWN'))]),
    ('raw-negative-pgrp', [CustomEntry(raw=stat_text(group='-1'))]),
    ('raw-negative-start-ticks', [CustomEntry(raw=stat_text(start='-1'))]),
    ('raw-bytes-type', [CustomEntry(raw=stat_text().encode())]),
    ('raw-none-type', [CustomEntry(raw=None)]),
    ('raw-negative-ppid', [CustomEntry(raw=stat_text().replace(' S 1 ', ' S -1 ', 1))]),
    ('raw-negative-session', [CustomEntry(raw=stat_text().replace(' S 1 100 1 ', ' S 1 100 -1 ', 1))]),
    ('entry-leading-zero', [CustomEntry(name='0100', raw=stat_text(pid='0100'))]),
    ('entry-unicode-digit', [CustomEntry(name='١٠٠', raw=stat_text(pid='١٠٠'))]),
    ('entry-zero', [CustomEntry(name='0', raw=stat_text(pid='0'))]),
    ('duplicate-entry', [CustomEntry(raw=stat_text()), CustomEntry(raw=stat_text())]),
    ('empty-process-list', []),
    ('short-fifty-field-tail', [CustomEntry(raw=stat_text(count=49))]),
    ('nonnumeric-unrelated-field', [CustomEntry(raw=stat_text().replace(' 0 ', ' INVALID ', 1))]),
    ('permission-error', [CustomEntry(error=PermissionError('synthetic'))]),
    ('earliest694-zombie-member', [CustomEntry(raw=stat_text(state='Z', group=str(leaders[1]['pgrp'])))]),
]:
    try: ns['scan_groups'](leaders, FakeProc(rows))
    except ns['GroupScanRefusal'] as error:
        assert error.report['finished_utc'] and error.report['groups'] == sorted({x['pgrp'] for x in leaders})
        assert error.report['members'] or error.report['errors'] or error.report['disappeared'] or not error.report['observations']
        if label in ('raw-pid-mismatch','raw-header-nonnumeric','raw-state-unknown',
                     'raw-negative-pgrp','raw-negative-start-ticks','raw-negative-ppid',
                     'raw-negative-session','short-fifty-field-tail','nonnumeric-unrelated-field'):
            assert error.report['errors'][0]['raw_stat'] == rows[0].raw
        json.dumps(error.report, allow_nan=False)
        retained_refusals.append(copy.deepcopy(error.report))
        correction_cases.append({'case':label,'rejected':True,'structured_report_retained':True})
    else: raise RuntimeError('V5 correction counterexample accepted: '+label)

class UnreadableProc:
    def iterdir(self): raise PermissionError('synthetic directory enumeration denied')
try: ns['scan_groups'](leaders, UnreadableProc())
except ns['GroupScanRefusal'] as error:
    assert error.report['errors'] and error.report['observations'] == []
    retained_refusals.append(copy.deepcopy(error.report))
    correction_cases.append({'case':'directory-enumeration-error','rejected':True,'structured_report_retained':True})
else: raise RuntimeError('directory enumeration failure accepted')

valid_cases = []
for label, raw in [
    ('comm-spaces-and-close-paren',stat_text(comm='fixture ) name')),
    ('comm-open-and-close-parens',stat_text(comm='(fixture) ((name))')),
    ('comm-newline',stat_text(comm='fixture\nname')),
    ('without-final-LF',stat_text().rstrip('\n')),
    ('signed-unrelated-field',stat_text().replace(' 0 ', ' -1 ', 1)),
    ('zero-nonnegative-group-and-start',stat_text(group='0', start='0')),
]:
    report = ns['scan_groups'](leaders, FakeProc([CustomEntry(raw=raw)]))
    assert report['observations'][0]['raw_stat'] == raw and not report['errors']
    valid_cases.append({'case':label,'accepted':True})
for state in 'RSDZTtXxKWPI':
    report = ns['scan_groups'](leaders, FakeProc([CustomEntry(raw=stat_text(state=state))]))
    assert report['observations'][0]['state'] == state
    valid_cases.append({'case':'recognized-state-'+state,'accepted':True})

# Every retained real-looking row is a repository JSON fixture only.
recorded_rows_checked = 0
for gate in (native,promotion):
    for row in records[gate['recorded_absence_path']]['observations']:
        assert ns['same_json'](ns['parse_proc_stat'](str(row['pid']),row['raw_stat']),row)
        recorded_rows_checked += 1
assert recorded_rows_checked == 333

# Exercise only extracted main's refusal-recording branch with fake every effect.
# No real preflight, process identity read, output path, subprocess or stdout.
main_tree = ast.Module(body=[functions['main']],type_ignores=[])
outputs, printed = {}, []
refusal = ns['GroupScanRefusal'](retained_refusals[0])
def refuse_preflight(snapshot): raise refusal
def fake_save(name,value):
    assert name not in outputs
    outputs[name] = copy.deepcopy(value)
main_ns = dict(optimization_guard=lambda:None, fresh=lambda paths:None,
    BUILD=Path('/FICTIONAL/build'), EVIDENCE=Path('/FICTIONAL/evidence'),
    LOG=Path('/FICTIONAL/log'), OUT=SimpleNamespace(mkdir=lambda:None),
    save=fake_save, utc=lambda:'2000-01-01T00:00:00+00:00',
    os=SimpleNamespace(getpid=lambda:100), preflight=refuse_preflight,
    Snapshot=lambda:object(), traceback=SimpleNamespace(format_exc=lambda:'SYNTHETIC TRACE'),
    GroupScanRefusal=ns['GroupScanRefusal'], json=json, print=lambda *a,**k:printed.append(a))
exec(compile(main_tree,'<fictional-main-refusal>','exec'),main_ns)
try: main_ns['main']()
except SystemExit as error: assert error.code == 1
else: raise RuntimeError('refusal main did not exit1')
assert ns['same_json'](outputs['launch-failure.json']['prior_group_scan'],refusal.report)
assert outputs['outer-outcome.json']['producer_exit_code'] is None
assert outputs['outer-outcome.json']['proof_acceptance'] is False
assert outputs['outer-outcome.json']['full_port_complete'] is False
assert outputs['outer-outcome.json']['status'] == 'launcher_refused_or_failed'
assert set(outputs) == {'launch-start.json','launch-failure.json','outer-outcome.json'}

# Strict parser negatives and no bool/int/float equality waiver.
strict_cases = []
for label, value in [('duplicate','{"x":1,"x":2}'),('nested-duplicate','{"x":{"y":1,"y":2}}'),
                     ('nan','{"x":NaN}'),('infinity','{"x":Infinity}'),
                     ('overflow','{"x":1e999}'),('trailing','{} {}')]:
    try: ns['strict_json_loads'](value)
    except ValueError: strict_cases.append({'case':label,'rejected':True})
    else: raise RuntimeError('invalid JSON accepted: '+label)
assert not ns['same_json'](True,1) and not ns['same_json'](1,1.0)
record = {'schema':'hol100_v5_pure_failure_predecessor_tests_v1','source_sha256':sha(P),
    'plan_sha256':sha(PLAN),'harness_sha256':sha(Path(__file__)),
    'original_v4_baseline_count':4,'original_v4_negative_count':len(cases),
    'original_v4_negatives':cases,'correction_negatives':correction_cases,
    'correction_valid_cases':valid_cases,'strict_json_negatives':strict_cases,
    'recorded_raw_stat_rows_checked':recorded_rows_checked,
    'refusal_report_reaches_fictional_main_failure_record':True,
    'all38_predecessor_groups_in_scan':True,
    'native_and694_exact_failure_gates_unchanged_ast':True,
    'HOL242_origin_106commands_resources_unchanged':True,
    'fictional_main_only':True,'actual_launcher_import_or_execution':False,
    'actual_preflight':False,'actual_process_reads':False,
    'actual_native_or_proof_artifact_read':False,'proof_tools_or_lock':False,
    'proof_acceptance':False,'full_port_complete':False}
with (OUT/'pure-gate-tests-v1.json').open('x') as stream:
    json.dump(record,stream,indent=2,sort_keys=True);stream.write('\n')
print(json.dumps({'original_baselines':4,'original_negatives':len(cases),
 'correction_negatives':len(correction_cases),'valid_correction_cases':len(valid_cases),
 'strict_json_negatives':len(strict_cases),'recorded_rows':recorded_rows_checked,
 'source_sha256':sha(P)},sort_keys=True))
