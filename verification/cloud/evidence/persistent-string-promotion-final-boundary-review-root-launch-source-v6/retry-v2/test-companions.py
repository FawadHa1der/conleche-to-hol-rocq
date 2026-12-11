"""Source AST and in-memory parameter tests only; do not invoke either helper."""
import ast
import copy
import hashlib
import json
from pathlib import Path
import sys
from unittest.mock import patch

H = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-final-boundary-review-root-launch-source-v6/retry-v2')
source = (H / 'build-companions.py').read_bytes()
g = {'__name__': '_boundary_launch_companion_generator_test', '__file__': str(H / 'build-companions.py')}
exec(compile(source, str(H / 'build-companions.py'), 'exec', dont_inherit=True, optimize=0), g)
pending_raw = (H / 'PARAMETERS.pending.json').read_bytes()
pending = json.loads(pending_raw)
parameters = copy.deepcopy(pending)
for key, ref in parameters['descriptors'].items():
    if ref['path'] is None:
        assert key == 'binding'
        ref['path'] = str(g['E'] / 'persistent-string-promotion-boundary-selection-fictional/boundary-bindings.json')
    ref['sha256'] = hashlib.sha256(('fictional-reference:' + key).encode()).hexdigest()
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


check('fictional complete parameters validate without metadata reads', True, lambda: g['validate_parameters'](parameters))
check('pending parameters refuse', False, lambda: g['validate_parameters'](pending))
for key in parameters['descriptors']:
    sample = copy.deepcopy(parameters)
    sample['descriptors'][key]['sha256'] = None
    check(key + ' pending hash refuses', False, lambda sample=sample: g['validate_parameters'](sample))
for key in parameters['descriptors']:
    sample = copy.deepcopy(parameters)
    sample['descriptors'][key]['path'] = None
    check(key + ' pending path refuses', False, lambda sample=sample: g['validate_parameters'](sample))
for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
    sample = copy.deepcopy(parameters)
    sample[key] = True
    check(key + ' authority refuses', False, lambda sample=sample: g['validate_parameters'](sample))
for value in (None, str(g['E'] / 'persistent-string-promotion-final-absence-root-launch-v5')):
    sample = copy.deepcopy(parameters)
    sample['absence_root_launch_directory'] = value
    check('unresolved or stale absence launch directory refuses ' + repr(value), False,
          lambda sample=sample: g['validate_parameters'](sample))
sample = copy.deepcopy(parameters)
sample['descriptors']['capture_actual_acceptance']['path'] = str(g['C'] / 'wrong-acceptance.json')
check('fixed actual acceptance path substitution refuses', False, lambda: g['validate_parameters'](sample))
sample = copy.deepcopy(parameters)
sample['descriptors']['binding']['path'] = '/tmp/fictional-binding.json'
check('binding outside explicit evidence domain refuses', False, lambda: g['validate_parameters'](sample))


def pending_cli():
    reads = []
    def read(path):
        reads.append(str(path))
        assert path == H / 'PARAMETERS.pending.json'
        return pending_raw
    def forbidden(*args, **kwargs):
        raise AssertionError('pending CLI attempted output or filesystem probe')
    with patch.object(sys, 'argv', ['build-companions.py', '--parameters-path', str(H / 'PARAMETERS.pending.json'),
                                   '--parameters-sha256', hashlib.sha256(pending_raw).hexdigest()]), \
            patch.object(Path, 'read_bytes', read), patch.object(Path, 'open', forbidden), \
            patch.object(Path, 'exists', forbidden), patch.object(Path, 'is_symlink', forbidden):
        try:
            g['main']()
        except ValueError:
            assert reads == [str(H / 'PARAMETERS.pending.json')]
            return
    raise AssertionError('pending CLI accepted')


check('pending CLI stops before baseline reads or candidate writes', True, pending_cli)
literal_counts = {}
for name, expected in g['BASELINES'].items():
    raw = (g['OLD'] / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected
    original = raw.decode()
    generated, report = g['generate_source'](name, original, parameters)
    literal_counts[name] = report['literal_count']
    check(name + ' preserves every function byte and AST', True,
          lambda report=report, name=name: good(report['all_function_bytes_and_AST_unchanged']
               and report['all_other_AST_unchanged'] and len(report['unchanged_functions']) ==
               (6 if name == 'issue-capsule.py' else 5), 'conserved helpers'))
    check(name + ' candidate parses without import or invocation', True, lambda generated=generated: ast.parse(generated))
    check(name + ' changed baseline bytes refuse', False,
          lambda name=name, original=original: g['generate_source'](name, original + '\n', parameters))
    check(name + ' pending descriptors cannot generate', False,
          lambda name=name, original=original: g['generate_source'](name, original, pending))
    old_constants = [node.value for node in ast.walk(ast.parse(original)) if isinstance(node, ast.Constant) and type(node.value) is int]
    new_constants = [node.value for node in ast.walk(ast.parse(generated)) if isinstance(node, ast.Constant) and type(node.value) is int]
    check(name + ' every numeric cap and field census remains unchanged', True,
          lambda old_constants=old_constants, new_constants=new_constants: good(old_constants == new_constants, 'numeric AST conserved'))
    if name == 'confirm-boundary.py':
        old_cli = [node.value for node in ast.walk(ast.parse(original)) if isinstance(node, ast.Constant)
                   and type(node.value) is str and node.value.startswith('--')]
        new_cli = [node.value for node in ast.walk(ast.parse(generated)) if isinstance(node, ast.Constant)
                   and type(node.value) is str and node.value.startswith('--')]
        check('confirmation retains three actual hash CLI arguments', True,
              lambda: good(old_cli == new_cli == ['--collection-sha256', '--outcome-sha256', '--capsule-sha256'], 'unchanged CLI'))

result = {'schema': 'persistent_string_promotion_boundary_root_launch_v6_fictional_source_checks_v1',
          'generator': {'path': str(H / 'build-companions.py'), 'sha256': hashlib.sha256(source).hexdigest()},
          'total': len(cases), 'positive': sum(case['accepted'] for case in cases),
          'refusal': sum(not case['accepted'] for case in cases), 'cases': cases,
          'literal_replacement_counts': literal_counts, 'all_11_helper_functions_conserved': True,
          'fictional_descriptors_only_in_memory': True, 'candidate_helpers_written': False,
          'actual_metadata_or_payloads_read_or_statted': False, 'capsule_or_boundary_confirmation_executed': False,
          'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
with (H / 'fictional-results.json').open('xb') as stream:
    stream.write((json.dumps(result, indent=2, sort_keys=True) + '\n').encode())
print(json.dumps({key: value for key, value in result.items() if key != 'cases'}, sort_keys=True))
