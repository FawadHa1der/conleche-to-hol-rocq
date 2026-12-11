"""Static contract and source mutation tests; no confirmation execution."""
import ast
import copy
import hashlib
import json
from pathlib import Path

H = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-boundary-review-root-launch-source-v6/retry-v2/confirm-static-v1')
raw = (H / 'derive-confirm.py').read_bytes()
g = {'__name__': '_static_confirm_source_tests', '__file__': str(H / 'derive-confirm.py')}
exec(compile(raw, str(H / 'derive-confirm.py'), 'exec', dont_inherit=True, optimize=0), g)
def pinned(path, digest):
    data = path.read_bytes()
    assert hashlib.sha256(data).hexdigest() == digest
    return data
command = json.loads(pinned(g['D'] / 'command-template.json', g['COMMAND_SHA']))
terminal = json.loads(pinned(g['D'] / 'terminal-collection-contract.json', g['TERMINAL_SHA']))
source = pinned(g['BASELINE'], g['BASELINE_SHA']).decode()
cases = []
def check(name, accepted, call):
    try:
        call()
    except (ValueError, AssertionError, TypeError, KeyError) as error:
        if accepted:
            raise
        cases.append({'name': name, 'accepted': False, 'error': str(error)})
    else:
        assert accepted, name + ' unexpectedly accepted'
        cases.append({'name': name, 'accepted': True})
def good(value, message):
    assert value, message
check('exact frozen inert command and terminal contracts accept', True, lambda: g['validate_static'](command, terminal))
for key, value in (('schema', 'wrong'), ('capsule_path', '/tmp/wrong'),
                   ('actual_root_capsule', {'path': '/tmp/fictional', 'sha256': None}),
                   ('execution_authorization', True), ('compiler_launch_authorized', True),
                   ('proof_acceptance', True), ('full_port_complete', True)):
    sample = copy.deepcopy(command)
    sample[key] = value
    check('command ' + key + ' alteration refuses', False, lambda sample=sample: g['validate_static'](sample, terminal))
for index, value in ((5, '/tmp/wrong-source.py'), (6, 'f' * 64), (7, 'e' * 64), (8, 'd' * 64)):
    sample = copy.deepcopy(command)
    sample['argv'][index] = value
    check('command argv ' + str(index) + ' alteration refuses', False, lambda sample=sample: g['validate_static'](sample, terminal))
for key, value in (('schema', 'wrong'), ('collection_path', '/tmp/wrong-collection'),
                   ('outcome_path', '/tmp/wrong-outcome'), ('poll_fields', ['tool', 'arguments', 'tool_result']),
                   ('proof_acceptance', True), ('full_port_complete', True)):
    sample = copy.deepcopy(terminal)
    sample[key] = value
    check('terminal ' + key + ' alteration refuses', False, lambda sample=sample: g['validate_static'](command, sample))
generated, conservation = g['generate'](source)
check('seven literal changes retain five complete function bytes and AST', True,
      lambda: good(conservation['literal_count'] == 7 and len(conservation['unchanged_functions']) == 5
                   and conservation['all_function_bytes_and_AST_unchanged'] and conservation['all_other_AST_unchanged'], 'conservation'))
check('changed baseline bytes refuse before generation', False, lambda: g['generate'](source + '\n'))
check('generated confirmation parses without invocation', True, lambda: ast.parse(generated))
def constants(text, kind):
    return [node.value for node in ast.walk(ast.parse(text)) if isinstance(node, ast.Constant) and type(node.value) is kind]
check('all numeric caps and field counts conserved', True, lambda: good(constants(source, int) == constants(generated, int), 'numeric literals'))
check('all three actual hash CLI arguments remain runtime inputs', True,
      lambda: good([value for value in constants(generated, str) if value.startswith('--')]
                   == ['--collection-sha256', '--outcome-sha256', '--capsule-sha256'], 'CLI inputs'))
result = {'schema': 'persistent_string_promotion_boundary_confirm_v6_static_source_tests_v1',
          'generator': {'path': str(H / 'derive-confirm.py'), 'sha256': hashlib.sha256(raw).hexdigest()},
          'total': len(cases), 'positive': sum(case['accepted'] for case in cases),
          'refusal': sum(not case['accepted'] for case in cases), 'cases': cases,
          'generated_helper_executed': False, 'actual_runtime_artifacts_read': False,
          'proof_acceptance': False, 'full_port_complete': False}
with (H / 'test-results.json').open('xb') as stream:
    stream.write((json.dumps(result, indent=2, sort_keys=True) + '\n').encode())
print(json.dumps({key: value for key, value in result.items() if key != 'cases'}, sort_keys=True))
