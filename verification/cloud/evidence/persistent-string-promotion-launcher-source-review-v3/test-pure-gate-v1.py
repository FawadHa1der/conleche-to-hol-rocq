"""Extract only the pure predecessor predicate; never import/run the launcher."""
import ast
import copy
import datetime
import hashlib
import json
from pathlib import Path

C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = C / 'evidence/persistent-string-promotion-launcher-source-review-v3'
P = C / 'evidence/launch-persistent-string-promotion-actual-v3.py'
OLD = C / 'evidence/launch-persistent-string-promotion-actual-v2.py'
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
tree = ast.parse(P.read_text())
fn = next(n for n in tree.body if isinstance(n, ast.FunctionDef) and n.name == 'verify_native_failure')
NATIVE = Path('/workspace/.proof-native/native-core-jobs-v1/conagua/20261204T062720-214457ab7b844ec0a7f93e59cbbafd99')
collection = C / 'evidence/native-conagua-default-actual-launch-v1/outer-session-collection.json'
outcome = collection.parent / 'outer-outcome.json'
receipt_path = NATIVE / 'receipt.json'
phase_path = Path('/workspace/.proof-native/native-core-attempts/conagua-default-v1/phase.json')
recorded_absence = collection.parent / 'post-terminal-group-absence.json'
diagnosis_path = C / 'evidence/native-conagua-default-failure-v1/root-failure-observation.json'
env = dict(NATIVE=NATIVE, collection=collection, outcome=outcome, receipt_path=receipt_path,
           phase_path=phase_path, recorded_absence=recorded_absence, diagnosis_path=diagnosis_path)
assignment = next(n for n in tree.body if isinstance(n, ast.Assign) and any(isinstance(t, ast.Name) and t.id == 'native_pins' for t in n.targets))
pins = eval(compile(ast.Expression(assignment.value), str(P), 'eval'), env)
ns = dict(datetime=datetime, json=json, receipt_path=receipt_path, native_pins=pins)
exec(compile(ast.Module(body=[fn], type_ignores=[]), str(P), 'exec'), ns)
read = lambda p: json.loads(p.read_text())
snap = C / 'evidence/native-conagua-default-failure-v1'
args = [read(collection), read(outcome), read(snap / 'receipt.json'), read(snap / 'request.json'),
        read(snap / 'phase.json'), read(recorded_absence), read(diagnosis_path)]
gate = ns['verify_native_failure']
gate(*copy.deepcopy(args))
cases = []

def attack(label, index, path, replacement):
    data = copy.deepcopy(args)
    target = data[index]
    for key in path[:-1]:
        target = target[key]
    target[path[-1]] = replacement
    try:
        gate(*data)
    except (AssertionError, KeyError, ValueError, TypeError):
        cases.append({'case': label, 'rejected': True})
        return
    raise RuntimeError('counterexample accepted: ' + label)

for row in [
    ('collection-exit0', 0, ['tool_result', 'exit_code'], 0),
    ('collection-bool', 0, ['tool_result', 'exit_code'], True),
    ('wrong-session', 0, ['session_id'], 2971),
    ('output-mismatch', 0, ['tool_result', 'output'], '{}'),
    ('outcome-exit0', 1, ['outer_exit_code'], 0),
    ('receipt-bool', 2, ['exit_code'], True),
    ('receipt-success', 2, ['status'], 'command_passed_not_proof_accepted'),
    ('resource-cut', 2, ['failure'], 'RuntimeError: process-group RSS cap'),
    ('stop-action', 2, ['stop_action'], {}),
    ('request-command', 3, ['command'], ['fake']),
    ('request-schema-bool', 3, ['schema'], True),
    ('phase-passed', 4, ['status'], 'passed'),
    ('phase-other-error', 4, ['error'], 'other'),
    ('build-failed', 4, ['commands', 0, 'exit_code'], 1),
    ('freshness-bool', 4, ['commands', 1, 'exit_code'], False),
    ('phase-log-hash', 4, ['commands', 0, 'log_sha256'], '0' * 64),
    ('absence-other-receipt', 5, ['receipt', 'sha256'], '0' * 64),
    ('absence-member', 5, ['members'], [{}]),
    ('absence-error', 5, ['errors'], [{}]),
    ('absence-incomplete', 5, ['observations'], args[5]['observations'][:-1]),
    ('absence-before-terminal', 5, ['started_utc'], '2026-12-04T01:00:00+00:00'),
    ('hidden-observed-member', 5, ['observations', 0, 'pgrp'], 159566),
    ('wrong-admissions', 6, ['admitted_declarations'], []),
    ('native-acceptance', 6, ['build_integrity_accepted'], True),
    ('proof-acceptance', 4, ['proof_acceptance'], True),
]:
    attack(*row)

a, b = OLD.read_text(), P.read_text()
assert sha(OLD) == '0e17ded34162255056f17626e54cb6e9681f7cc46c9f3861bfb20cd6508b8bcc'
assert a[a.index('launch = BASE'):a.index('# The prior actual process')] == b[b.index('launch = BASE'):b.index('# This exact failed native phase')]
oldtail = a[a.index("leader = receipt['leader']\nscan ="):]
newtail = b[b.index("leader = receipt['leader']\nscan ="):]
newtail = newtail.replace("# Retain the exact failure controls through the live scheduling observations.\nfor path, digest in native_pins.items():\n    check(path, digest)\n", '').replace("    'native_failure_scheduling_gate': native_terminal, 'native_failure_control_sha256': native_pins,\n", '')
assert oldtail == newtail
record = {'schema': 'promotion694_v3_pure_predecessor_gate_tests_v1', 'launcher_sha256': sha(P),
          'harness_sha256': sha(Path(__file__)), 'baseline_passed': True,
          'negative_cases': cases, 'negative_count': len(cases),
          'proof_recipe_prefix_and_resource_freshness_launch_tail_byte_identical': True,
          'prior_static_harness_failure': 'Wrong new-source start offset after changed docstring; corrected comparison only, no source repair or launcher execution.',
          'launcher_top_level_executed': False, 'actual_launcher_or_proof_job': False,
          'native_build_scan_or_object_read': False, 'process_or_lock_used': False,
          'proof_acceptance': False, 'full_port_complete': False}
with (E / 'pure-native-failure-gate-tests-v1.json').open('x') as stream:
    json.dump(record, stream, indent=2, sort_keys=True)
    stream.write('\n')
print(json.dumps({'positive': 1, 'negative': len(cases), 'source_sha256': sha(P)}, sort_keys=True))
