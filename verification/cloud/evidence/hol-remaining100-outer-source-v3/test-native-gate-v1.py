"""Pure AST-extracted scheduling predicates; no launcher/module/preflight execution."""
import ast
import copy
import datetime
import hashlib
import json
import math
from pathlib import Path
from types import SimpleNamespace

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = C / 'evidence/hol-remaining100-outer-source-v3'
P = C / 'evidence/launch-hol-remaining100-actual-v3.py'
OLD = C / 'evidence/launch-hol-remaining100-actual-v2.py'
PLAN = C / 'remaining100-outer-launch-candidate-v3.json'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
read = lambda p: json.loads(p.read_text())
plan = read(PLAN)
gate = plan['predecessors']['native']
tree = ast.parse(P.read_text())
oldtree = ast.parse(OLD.read_text())
selected = {'require', 'integer', 'timestamp', 'collected', 'terminal_receipt', 'failed_native', 'predecessors'}
nodes = [n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name in selected]
snap = ast.parse((C / 'hol_remaining100_snapshot_v2.py').read_text())
nodes += [n for n in snap.body if isinstance(n, ast.FunctionDef) and n.name in ('same_json', 'strict_json_loads')]
ns = dict(datetime=datetime, json=json, math=math, Path=Path,
          ROOT=C.parent.parent, contract=SimpleNamespace(RUNNER_SHA='d6b55adeaba14a255d411e9fc37bad94a2850e5d0db41ea666de44f3a1c90de6'))
exec(compile(ast.Module(body=nodes, type_ignores=[]), str(P), 'exec'), ns)
records = {}
source = C / 'evidence/native-conagua-default-failure-v1'
for path in gate['failure_control_sha256']:
    if path.endswith('.json'):
        local = Path(path) if str(path).startswith(str(C)) else source / Path(path).name
        records[path] = read(local)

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

baseline = FakeSnapshot()
ns['failed_native'](baseline, gate)
assert baseline.files[:10] == list(gate['failure_control_sha256'].items())
for path, expected in baseline.json_pins:
    assert expected == gate['failure_control_sha256'][path]
cases = []

def attack(label, record_path, keys, replacement):
    data = copy.deepcopy(records)
    target = data[record_path]
    for key in keys[:-1]:target = target[key]
    target[keys[-1]] = replacement
    try:ns['failed_native'](FakeSnapshot(data), gate)
    except (ValueError, KeyError, TypeError):
        cases.append({'case': label, 'rejected': True})
        return
    raise RuntimeError('counterexample accepted: ' + label)

cp, op, rp = gate['collection_path'], gate['outcome_path'], gate['receipt_path']
ip = str(Path(rp).with_name('request.json'))
pp, ap, dp = gate['phase_path'], gate['recorded_absence_path'], gate['failure_diagnosis_path']
for row in [
    ('native-success-collection', cp, ['tool_result', 'exit_code'], 0),
    ('native-bool-exit', cp, ['tool_result', 'exit_code'], True),
    ('wrong-collected-session', cp, ['session_id'], 2971),
    ('collection-output-mismatch', cp, ['tool_result', 'output'], '{}'),
    ('receipt-success', rp, ['exit_code'], 0),
    ('receipt-bool-schema', rp, ['schema'], True),
    ('receipt-resource-stop', rp, ['status'], 'resource_stopped'),
    ('receipt-unexpected-outputs', rp, ['outputs'], {}),
    ('request-policy-coercion', ip, ['policy', 'rss_cap_bytes'], float(16 * 1024**3)),
    ('request-command-mismatch', ip, ['command'], ['fake']),
    ('phase-success', pp, ['status'], 'passed'),
    ('wrong-phase-error', pp, ['error'], 'other'),
    ('native-build-failed', pp, ['commands', 0, 'exit_code'], 1),
    ('native-freshness-bool', pp, ['commands', 1, 'exit_code'], False),
    ('phase-log-hash-mismatch', pp, ['commands', 0, 'log_sha256'], '0' * 64),
    ('diagnosis-accepted', dp, ['build_integrity_accepted'], True),
    ('diagnosis-wrong-admissions', dp, ['admitted_declarations'], []),
    ('absence-wrong-receipt', ap, ['receipt', 'sha256'], '0' * 64),
    ('absence-live-member', ap, ['members'], [{}]),
    ('absence-error', ap, ['errors'], [{}]),
    ('absence-incomplete', ap, ['observations'], records[ap]['observations'][:-1]),
    ('absence-hidden-member', ap, ['observations', 0, 'pgrp'], 159566),
    ('absence-before-finish', ap, ['started_utc'], '2026-12-04T01:00:00+00:00'),
    ('native-proof-acceptance', pp, ['proof_acceptance'], True),
]:attack(*row)

# Native failure alone cannot bypass the still-missing future694 collection.
try:ns['predecessors'](FakeSnapshot(), plan)
except KeyError as exc:
    assert str(plan['predecessors']['promotion694']['collection_path']) in str(exc)
    cases.append({'case': 'native-failure-without-actual694-success', 'rejected': True})
else:raise RuntimeError('694 success gate bypassed')

# Success collection/kernel predicates and the complete downstream producer path
# remain identical. No broader old tests or live preflight are invoked here.
old_functions = {n.name: n for n in oldtree.body if isinstance(n, ast.FunctionDef)}
new_functions = {n.name: n for n in tree.body if isinstance(n, ast.FunctionDef)}
for name in ('optimization_guard', 'require', 'integer', 'utc', 'timestamp', 'fresh', 'save',
             'collected', 'terminal_receipt', 'scan_groups'):
    assert ast.dump(old_functions[name], include_attributes=False) == ast.dump(new_functions[name], include_attributes=False), name
oldplan = read(C / 'remaining100-root-outer-launch-plan-v2.json')
for key in ('argv', 'build_dir', 'evidence_dir', 'producer_plan_sha256', 'root_review',
            'interpreter_observation_sha256', 'python', 'resource_policy'):
    assert ns['same_json'](oldplan[key], plan[key]), key
for key in ('argv', 'build', 'expected_request', 'expected_request_sha256', 'kernel_argv',
            'request_path', 'result_path', 'actual_kernel_receipt_sha256', 'actual_terminal_collection_sha256'):
    assert ns['same_json'](oldplan['predecessors']['promotion694'][key], plan['predecessors']['promotion694'][key]), key
assert plan['predecessors']['promotion694']['actual_kernel_receipt_sha256'] is None
assert plan['predecessors']['promotion694']['actual_terminal_collection_sha256'] is None
record = {'schema': 'hol100_v3_pure_failure_predecessor_tests_v1', 'source_sha256': sha(P),
          'plan_sha256': sha(PLAN), 'harness_sha256': sha(Path(__file__)),
          'baseline_passed': True, 'negative_cases': cases, 'negative_count': len(cases),
          'all_ten_native_pins_requested': True, 'all_native_json_reads_explicitly_anchored': True,
          'success_collection_kernel_and_resource_helpers_unchanged': True,
          'whole106_command_recipe_and_HOL242_producer_plan_unchanged': True,
          'actual694_terminal_values_invented': False,
          'actual_launcher_import_or_execution': False, 'actual_preflight': False,
          'actual_native_or_proof_artifact_read': False, 'proof_tools_or_lock': False,
          'proof_acceptance': False, 'full_port_complete': False}
with (E / 'pure-gate-tests-v1.json').open('x') as stream:
    json.dump(record, stream, indent=2, sort_keys=True)
    stream.write('\n')
print(json.dumps({'baseline': 1, 'negative': len(cases), 'source_sha256': sha(P)}, sort_keys=True))
