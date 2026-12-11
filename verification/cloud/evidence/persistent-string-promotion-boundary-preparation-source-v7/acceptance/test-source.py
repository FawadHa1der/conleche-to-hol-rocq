"""Pure fictional acceptance parameters and AST checks; never run the helper."""
import ast
import copy
import hashlib
import json
from pathlib import Path

H = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v7/acceptance')
ns = {'__name__': '_source_only_acceptance_tests', '__file__': str(H / 'build-acceptance.py')}
generator = (H / 'build-acceptance.py').read_bytes()
exec(compile(generator, str(H / 'build-acceptance.py'), 'exec'), ns)
baseline = ns['BASELINE'].read_bytes()
assert hashlib.sha256(baseline).hexdigest() == ns['BASELINE_SHA']
cases = []


def check(name, accept, call):
    try:
        call()
    except (ValueError, AssertionError, TypeError, KeyError) as error:
        assert not accept, (name, str(error))
        cases.append({'name': name, 'accepted': False, 'error': str(error)})
    else:
        assert accept, name + ' unexpectedly accepted'
        cases.append({'name': name, 'accepted': True})


def fictional_sha(label):
    return hashlib.sha256(('fictional-source-only-' + label).encode()).hexdigest()


pending = json.loads((H / 'PARAMETERS.pending.json').read_bytes())
check('pending template/terminal hashes reject before generation', False,
      lambda: ns['validate_parameters'](pending))
parameters = copy.deepcopy(pending)
parameters['command_template']['sha256'] = fictional_sha('command-template')
parameters['terminal_contract']['sha256'] = fictional_sha('terminal-contract')
parameters['binding']['sha256'] = fictional_sha('binding')
parameters['selected_history']['sha256'] = fictional_sha('history')
parameters['input_count'] = 2
parameters['input_bytes'] = 13
check('fully explicit fictional parameters accepted in memory', True,
      lambda: ns['validate_parameters'](parameters))


def changed(key, value, subkey=None):
    result = copy.deepcopy(parameters)
    if subkey is None:
        result[key] = value
    else:
        result[key][subkey] = value
    return result


for key in ('command_template', 'terminal_contract', 'binding', 'selected_history'):
    check(key + ' missing SHA refused', False,
          lambda key=key: ns['validate_parameters'](changed(key, None, 'sha256')))
    check(key + ' different path refused', False,
          lambda key=key: ns['validate_parameters'](changed(key, '/tmp/other.json', 'path')))
for key in ('input_count', 'input_bytes'):
    for value in (None, True, 0, -1, 2**40):
        check(key + ' rejects ' + repr(value), False,
              lambda key=key, value=value: ns['validate_parameters'](changed(key, value)))
for key in ('leader_count', 'control_count'):
    for value in (None, True, 1):
        check(key + ' rejects wrong primitive census ' + repr(value), False,
              lambda key=key, value=value: ns['validate_parameters'](changed(key, value)))
for value in (None, [35992, 46479, 72360, 87689], [True], [35992, 46479, 64642, 72360, 73700, 87689, None]):
    check('wrong or null-containing sessions refused ' + repr(value), False,
          lambda value=value: ns['validate_parameters'](changed('post_disposition_sessions', value)))
for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
    check('authority refused ' + key, False,
          lambda key=key: ns['validate_parameters'](changed(key, True)))
for key in ('actual_root_request', 'actual_tool_terminal_collection', 'actual_outcome'):
    check('actual artifact cannot be substituted into inert parameters ' + key, False,
          lambda key=key: ns['validate_parameters'](changed(key, {'path': '/tmp/fictional', 'sha256': fictional_sha(key)})))

source, report = ns['generate_source'](baseline.decode(), parameters)
check('all four definitions unchanged and exact literal-only AST delta', True,
      lambda: (report['function_bytes_and_AST_unchanged'] and report['all_other_AST_unchanged']) or (_ for _ in ()).throw(AssertionError()))
assert report['literal_replacement_count'] == 21
assert report['sessions_leader_control_counts_and_acceptance_generation_unchanged'] is True
tree = ast.parse(source)
for node in ast.walk(tree):
    if isinstance(node, ast.Constant):
        assert node.value not in ('persistent-string-promotion-boundary-preparation-v7',
                                  'persistent-string-promotion-boundary-preparation-root-launch-v7',
                                  'persistent-string-promotion-boundary-preparation-source-v6')
check('source remains parsable without importing or executing it', True, lambda: ast.parse(source))
check('altered baseline refused before source replacement', False,
      lambda: ns['generate_source'](baseline.decode() + '\n', parameters))

controls = list(range(100000, 100042))
binding = {'schema': 'persistent_string_promotion_v8_boundary_bindings_v1',
           'input_refs': {'/tmp/fictional-a': fictional_sha('a'), '/tmp/fictional-b': fictional_sha('b')},
           'all_known_control_pids': controls, 'post_disposition_jobs': [{'fictional': True}],
           'proof_acceptance': False, 'full_port_complete': False}
history = {'leaders': [{'fixture': i} for i in range(467)], 'control_pids': controls,
           'binding': parameters['binding'], 'post_disposition_sessions': parameters['post_disposition_sessions'],
           'jobs': binding['post_disposition_jobs'], 'proof_acceptance': False, 'full_port_complete': False}
command = {'schema': 'persistent_string_promotion_boundary_preparation_command_template_v1',
           'argv': ['fictional-python', '-I', '-B', '-c', '<fictional loader>',
                    str(ns['CAPTURE_SOURCE'] / 'prepare.py'), fictional_sha('source'), fictional_sha('source'), None],
           'actual_command_request': None, 'actual_root_request': None, 'actual_tool_terminal_collection': None,
           'proof_acceptance': False, 'full_port_complete': False}
terminal = {'poll_fields': ['tool', 'arguments', 'tool_result', 'recorded_utc'],
            'collection_path': str(ns['E'] / 'persistent-string-promotion-boundary-preparation-root-launch-v8/tool-terminal-collection.json'),
            'proof_acceptance': False, 'full_port_complete': False}
contract_raw = ns['CONTRACT'].read_bytes()
assert hashlib.sha256(contract_raw).hexdigest() == ns['CONTRACT_SHA']
contract = json.loads(contract_raw)
metadata = [command, terminal, binding, history, contract]
check('tiny fictional input map and in-memory history metadata accepted', True,
      lambda: ns['validate_metadata'](parameters, *metadata))


def metadata_changed(index, key, value):
    modified = copy.deepcopy(metadata)
    modified[index][key] = value
    return ns['validate_metadata'](parameters, *modified)


check('untimed polls refused', False,
      lambda: metadata_changed(1, 'poll_fields', ['tool', 'arguments', 'tool_result']))
check('occupied old collection generation refused', False,
      lambda: metadata_changed(1, 'collection_path', '/tmp/old'))
check('missing selected input refused', False, lambda: metadata_changed(2, 'input_refs', {}))
check('missing leader refused', False, lambda: metadata_changed(3, 'leaders', history['leaders'][:-1]))
check('missing control refused', False, lambda: metadata_changed(3, 'control_pids', controls[:-1]))
check('different session vector refused', False,
      lambda: metadata_changed(3, 'post_disposition_sessions', [35992]))
check('different selected job list refused', False, lambda: metadata_changed(3, 'jobs', []))
check('different selected binding refused', False,
      lambda: metadata_changed(3, 'binding', {'path': '/tmp/fictional', 'sha256': fictional_sha('other')}))
check('proof claim refused in metadata', False, lambda: metadata_changed(3, 'proof_acceptance', True))
old_contract_path = ns['E'] / 'persistent-string-promotion-boundary-preparation-acceptance-contract-v7.json'
old_contract = json.loads(old_contract_path.read_bytes())
assert {key for key in contract if contract[key] != old_contract[key]} == {
    'tool_terminal_collection_path'}
check('acceptance contract changes only collection path', True, lambda: None)

result = {'schema': 'persistent_string_promotion_capture_v7_acceptance_source_tests_v1',
          'generator': {'path': str(H / 'build-acceptance.py'), 'sha256': hashlib.sha256(generator).hexdigest()},
          'count': len(cases), 'positive': sum(case['accepted'] for case in cases),
          'refusals': sum(not case['accepted'] for case in cases), 'cases': cases,
          'actual_capture_or_acceptance_executed': False, 'generated_helper_executed': False,
          'runtime_artifacts_read': False, 'proof_acceptance': False, 'full_port_complete': False}
with (H / 'source-test-results.json').open('xb') as stream:
    stream.write(ns['encode'](result))
print(json.dumps({key: value for key, value in result.items() if key != 'cases'}, sort_keys=True))
