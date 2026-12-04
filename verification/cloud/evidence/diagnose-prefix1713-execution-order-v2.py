#!/usr/bin/env python3
"""Bounded read-only diagnosis; never imports or launches a proof producer."""
import ast
import collections
import datetime
import hashlib
import json
from pathlib import Path
import re
from types import SimpleNamespace

ROOT = Path('/workspace/conleche-to-hol-rocq')
CLOUD = ROOT / 'verification/cloud'
BUILD = Path('/workspace/.proof-native/worker-count-decision-prefix1713-v2')
ATTEMPT = BUILD / 'evidence/20261204T102401-d46c73a20b3d48519126bd2c65851025'
TERMINAL = CLOUD / 'evidence/failed-main-prefix1713-execute-actual-v2'
OUT = CLOUD / 'evidence/failed-main-prefix1713-execution-order-diagnosis-v2'
PINS = {
    BUILD / 'request.json': '278153641309837694d78234fd1ddf05f44a6b18e1755cd66304db1534ad850e',
    BUILD / 'preflight.json': '041e4bea37285949b6b4683b678798f023bf6a320e6e8947fcf9b3d72757c022',
    BUILD / 'source-plan.json': 'afcf9ecb713be346f1d5c6c184c22b0e864286c07b12a8c587255cf5e225ba05',
    BUILD / 'copy-manifest.json': 'f9d2ad8eddac285562a7b5d27397746d7923c91e2831218f4fe70bff8f7d805b',
    BUILD / 'failed-main-prefix-result.json': 'a3085690a551af885e684aef84c78c1854c4d0cd15458c479c022809312cecd4',
    BUILD / 'environment-applications/coqdep_sort.json': '4287dd389868eea0782f1dfeaf6fa88ffddbc25804f05bcc9b929b288aac0b85',
    BUILD / 'environment-results/coqdep_sort.json': '51c0707c1220725e0240ca4e041d4dc616d7cefb7473fe857a5a2f23d5967174',
    ATTEMPT / 'receipt.json': '9a6cc71e9b532b53a6cca3b4e9d7628940905bafa5a62868cc99a6d9021b60ed',
    ATTEMPT / 'command.log': 'fcef7d219a42ec9fb6801460092d7cc3afe349307a64562a9029400e255701e2',
    CLOUD / 'rocq_failed_main_prefix_common_v3.py': 'f25b01ef11fd2512b8c3d0295a6ed765f63ad65c81d3f15987a9bf91b1b17e79',
    CLOUD / 'rocq_failed_main_prefix_v3.py': 'e366955caf431a3edc988dfeec8b02f7290b7dce6c52697f11294deac472f5ae',
    CLOUD / 'review_rocq_failed_main_prefix_v3.py': 'a59f36b262d0b9f249a20c3c1c3db6fddee844d8b12ce19e9a1404c89dfb3551',
    CLOUD / 'rocq_extend.py': 'd68c6f2a844f83e35fccb12ae2877a0035f6c9ec4de7c3344fe8f9a3676b5aaa',
    CLOUD / 'rocq_fresh.py': 'b640fdbc3a6027ef85de1561dd918f8cf225321e6c39f4fd38bc48d046ce826f',
    TERMINAL / 'tool-terminal-collection.json': '6ebe90fa21a38236da7df40d8bd1a794d0a7e11e2e2771c9f5b8106608af7046',
    TERMINAL / 'outer-outcome.json': 'ecae975d5e42df738898121667863576bd9ef28011cc2cd6340b3d4ca428bd71',
}
UNPINNED_REPO_INPUTS = [TERMINAL / name for name in (
    'root-failure-observation.json', 'post-terminal-group-absence.json')]

def sha(data):
    return hashlib.sha256(data).hexdigest()

raw = {p: p.read_bytes() for p in [*PINS, *UNPINNED_REPO_INPUTS, Path(__file__)]}
for path, digest in PINS.items():
    assert sha(raw[path]) == digest, str(path)
def doc(path):
    return json.loads(raw[path])

plan = doc(BUILD / 'source-plan.json')
request = doc(BUILD / 'request.json')
preflight = doc(BUILD / 'preflight.json')
copies = doc(BUILD / 'copy-manifest.json')
result = doc(BUILD / 'failed-main-prefix-result.json')
receipt = doc(ATTEMPT / 'receipt.json')
application = doc(BUILD / 'environment-applications/coqdep_sort.json')
post = doc(BUILD / 'environment-results/coqdep_sort.json')
collection = doc(TERMINAL / 'tool-terminal-collection.json')
outcome = doc(TERMINAL / 'outer-outcome.json')
root = doc(TERMINAL / 'root-failure-observation.json')
absence = doc(TERMINAL / 'post-terminal-group-absence.json')
assert collection['session_id'] == 53314
assert collection['retained_result']['exit_code'] == outcome['outer_exit_code'] == 1
assert json.loads(collection['retained_result']['output']) == outcome
assert root['session_id'] == 53314 and root['outer_exit_code'] == 1
assert root['result_sha256'] == PINS[BUILD / 'failed-main-prefix-result.json']
assert not root['adjacency_started'] and not root['kernel_started']
assert not absence['errors'] and not absence['disappeared'] and not absence['members']
assert absence['launcher_pid_absent']
assert result['status'] == 'not_passed'
expected_row = {'label': 'coqdep_sort', 'receipt': str(ATTEMPT / 'receipt.json'),
                'receipt_sha256': PINS[ATTEMPT / 'receipt.json']}
assert result['commands'] == [expected_row]
assert "line 159, in execute" in result['exception']
assert result['exception'].endswith('RuntimeError: new sorted subset differs from exact reconstructed record\n')
assert receipt['exit_code'] == 0 and receipt['failure'] is None
assert receipt['status'] == 'command_passed_not_proof_accepted'
assert receipt['evidence_files']['command.log'] == PINS[ATTEMPT / 'command.log']
assert receipt['expected_outputs'] == [] and receipt['outputs'] == {}
assert receipt['cwd'] == str(BUILD)
assert receipt['command'] == ['/workspace/.proof-native/opam/conleche-linux/bin/coqdep',
    '-sort', '-R', '.', 'ConLeche', *[name + '.v' for name in plan['order']]]
assert application['command'] == receipt['command'] and application['cwd'] == receipt['cwd']
assert post['receipt'] == expected_row['receipt'] and post['receipt_sha256'] == expected_row['receipt_sha256']
assert post['application_sha256'] == PINS[BUILD / 'environment-applications/coqdep_sort.json']
assert post['post_environment_unchanged'] is True
for obj in (result, application):
    assert obj['request_sha256'] == PINS[BUILD / 'request.json']
    assert obj['preflight_sha256'] == PINS[BUILD / 'preflight.json']
for obj in (application, post):
    assert obj['environment_sha256'] == request['environment_sha256']
for name in ('source-plan.json', 'copy-manifest.json', 'request.json'):
    assert preflight['control_sha256'][name] == PINS[BUILD / name]
    assert receipt['inputs'][str(BUILD / name)] == PINS[BUILD / name]
assert set(copies) == set(plan['order']) == set(plan['modules'])
for obj in (plan, request, preflight, result, application, post, receipt, outcome, root, absence):
    assert obj['full_port_complete'] is False and obj['proof_acceptance'] is False
for obj in (request, preflight, result, application, post, outcome, root, absence):
    assert obj['usable_as_origin'] is False

# Execute ONLY these two small, inspected, pure function ASTs; no module imports,
# module top-level code, producer, auditor, compiler, lock, or subprocess calls.
def pure_function(filename, name, namespace):
    tree = ast.parse(raw[CLOUD / filename].decode())
    nodes = [node for node in tree.body if isinstance(node, ast.FunctionDef) and node.name == name]
    assert len(nodes) == 1
    code = compile(ast.Module(body=nodes, type_ignores=[]), filename + ':' + name, 'exec')
    exec(code, namespace)
    return namespace[name]
validate = pure_function('rocq_fresh.py', 'validate_order', {})
parse = pure_function('rocq_extend.py', 'parse_sort', {'re': re, 'Path': Path,
    'fresh': SimpleNamespace(validate_order=validate)})
actual = parse(raw[ATTEMPT / 'command.log'].decode(), plan)
validate(plan['order'], plan['modules'], plan['order'])
assert actual != plan['order']
positions = {name: i for i, name in enumerate(actual)}
old_positions = {name: i for i, name in enumerate(plan['order'])}
edges = [(dep, name) for name, row in plan['modules'].items() for dep in row['imports']]
assert len(actual) == len(set(actual)) == len(plan['order']) == 1713
assert all(positions[dep] < positions[name] and old_positions[dep] < old_positions[name] for dep, name in edges)
assert len(edges) == 19485
differences = [{'index': i, 'historical': old, 'actual': new}
               for i, (old, new) in enumerate(zip(plan['order'], actual)) if old != new]
assert len(differences) == 1320

# Pure regression checks establish that accepting a distinct valid topological
# order retains exact membership, no duplicates, strict tokens and dependency order.
fake = {'order': ['A', 'B', 'C'], 'modules': {
    'A': {'imports': []}, 'B': {'imports': []}, 'C': {'imports': ['A', 'B']}}}
positive = ['A.v B.v C.v', 'B.v A.v C.v']
negative = {'empty': '', 'missing': 'A.v B.v', 'extra': 'A.v B.v C.v D.v',
    'duplicate': 'A.v B.v C.v C.v', 'dependency_after_user': 'C.v A.v B.v',
    'alias': '../A.v B.v C.v', 'wrong_extension': 'A.vo B.v C.v',
    'non_source_noise': 'A.v B.v C.v warning'}
for text in positive:
    parse(text, fake)
for label, text in negative.items():
    try:
        parse(text, fake)
    except RuntimeError:
        pass
    else:
        raise AssertionError('negative accepted: ' + label)

for path, data in raw.items():
    assert path.read_bytes() == data, 'input changed during bounded review: ' + str(path)
OUT.mkdir(exist_ok=False)
snapshots = {}
for i, (path, data) in enumerate(raw.items()):
    dest = OUT / ('%02d-' % i + path.name)
    with dest.open('xb') as stream:
        stream.write(data)
    snapshots[str(dest)] = {'source': str(path), 'sha256': sha(data), 'size': len(data)}
report = {
    'schema': 'prefix1713_execution_order_independent_diagnosis_v2',
    'recorded_utc': datetime.datetime.now(datetime.timezone.utc).isoformat(),
    'status': 'extra_historical_order_equality_rejected_valid_topological_order',
    'checked_files': {str(p): sha(data) for p, data in raw.items()},
    'snapshots': snapshots, 'execution_session': 53314, 'outer_exit_code': 1,
    'actual_commands_recorded': ['coqdep_sort'], 'coqdep_sort_exit_code': 0,
    'new_adjacency_ran': False, 'new_kernel_ran': False,
    'actual_result_sha256': PINS[BUILD / 'failed-main-prefix-result.json'],
    'actual_receipt_sha256': PINS[ATTEMPT / 'receipt.json'],
    'actual_sort_log_sha256': PINS[ATTEMPT / 'command.log'],
    'frozen_plan_sha256': PINS[BUILD / 'source-plan.json'],
    'historical_order': plan['order'], 'actual_order': actual,
    'module_count': len(actual), 'dependency_edges_checked': len(edges),
    'duplicate_modules': [], 'missing_modules': [], 'extra_modules': [],
    'historical_order_violations': [], 'actual_order_violations': [],
    'different_positions': len(differences), 'first_differences': differences[:10],
    'first_difference_modules_both_have_no_local_imports': all(
        plan['modules'][n]['imports'] == [] for n in ['SourceTypedRefProtocol', 'ScanTypes']),
    'frozen_existing_parse_sort_accepts_actual_output': True,
    'pure_positive_cases': len(positive), 'pure_negative_cases': list(negative),
    'strict_repair_suggestion': [
        'Publish separately pinned V4 common, producer and completed auditor; retain all V3 bytes and failed generation.',
        'At producer line159 and common verify_commands line454, validate through unchanged strict parse_sort without requiring equality to historical full-sort-prefix order.',
        'Preserve historical prefix boundary, compile/reuse provenance, plan order, command argument order and all receipt/hash/environment/resource gates.',
        'Completed audit must reparse the exact receipt-bound raw sort log and retain mandatory full adjacency equality and recursive kernel checks.',
        'Test two distinct valid topological orders plus omitted, extra, duplicate, malformed, cyclic or reversed dependency cases; include exact observed recorded layout.',
        'Use a new generation only after source and launch review; never resume, rewrite or promote this failed generation.'
    ],
    'limits': [
        'No dependency command, compiler, kernel, producer, completed auditor, archive audit, payload walk or live process scan was run by this diagnosis.',
        'Only the exact listed live control, receipt and log files were read; full object/toolchain bytes were not read.',
        'Graph validity is relative to the pinned source plan; the fresh adjacency command did not run, so this is not fresh authoritative adjacency acceptance.',
        'Terminal absence is root-recorded evidence only; this diagnosis does not make a new live absence observation.',
        'The frozen original full-sort prefix and newly sorted subset need not have identical tie order; no stronger claim about the tool algorithm is made.'
    ],
    'source_modified': False, 'actual_jobs_launched_by_reviewer': 0,
    'proof_acceptance': False, 'usable_as_origin': False, 'full_port_complete': False,
}
with (OUT / 'report.json').open('x') as stream:
    json.dump(report, stream, indent=2, sort_keys=True)
    stream.write('\n')
print(json.dumps({'status': report['status'], 'report': str(OUT / 'report.json'),
    'report_sha256': sha((OUT / 'report.json').read_bytes()), 'checked_files': len(raw),
    'module_count': len(actual), 'edges': len(edges), 'different_positions': len(differences),
    'pure_cases_passed': len(positive) + len(negative), 'full_port_complete': False}, sort_keys=True))
