"""Finite source and in-memory fictional metadata tests; no physical capture."""
import ast
import copy
import hashlib
import json
from pathlib import Path
from unittest.mock import patch
import sys

H = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v7')
g = {'__name__': '_capture_source_generator_tests', '__file__': str(H / 'build-v7.py')}
generator_raw = (H / 'build-v7.py').read_bytes()
exec(compile(generator_raw, str(H / 'build-v7.py'), 'exec', dont_inherit=True, optimize=0), g)
pending_raw = (H / 'PARAMETERS.pending.json').read_bytes()
pending = g['strict_json'](pending_raw)
baselines = {}
for name, expected in g['BASELINES'].items():
    raw = (g['OLD'] / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected
    baselines[name] = raw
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


def fixture_sha(label):
    return hashlib.sha256(('fictional-only:' + label).encode()).hexdigest()


parameters = copy.deepcopy(pending)
for key in ('binding', 'selection_root_review'):
    parameters[key]['sha256'] = fixture_sha(key)
parameters.update(expected_input_count=2, expected_input_bytes=13)
check('complete fictional parameters validate in memory', True, lambda: g['validate_parameters'](parameters))
wrong_fixed_review = copy.deepcopy(parameters)
wrong_fixed_review['materializer_root_review']['sha256'] = fixture_sha('wrong-fixed-MAT6-review')
check('unchanged MAT6 root review substitution refuses', False, lambda: g['validate_parameters'](wrong_fixed_review))
check('retained pending parameters refuse', False, lambda: g['validate_parameters'](pending))

for key in ('binding', 'selection_root_review', 'materializer_root_review'):
    sample = copy.deepcopy(parameters)
    sample[key]['sha256'] = None
    check(key + ' unresolved hash refuses', False, lambda sample=sample: g['validate_parameters'](sample))
for key in ('expected_input_count', 'expected_input_bytes'):
    for value in (None, True, 0, 1.0):
        sample = copy.deepcopy(parameters)
        sample[key] = value
        check(key + ' refuses ' + repr(value), False, lambda sample=sample: g['validate_parameters'](sample))
for key, value in (('expected_input_count', 8193), ('expected_input_bytes', 2 * 2**30 + 1)):
    sample = copy.deepcopy(parameters)
    sample[key] = value
    check(key + ' finite cap refuses', False, lambda sample=sample: g['validate_parameters'](sample))
for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
    sample = copy.deepcopy(parameters)
    sample[key] = True
    check(key + ' authority refuses', False, lambda sample=sample: g['validate_parameters'](sample))
for key, value in (('binding', 'wrong-path'), ('materializer', 'wrong-hash')):
    sample = copy.deepcopy(parameters)
    sample[key]['path' if value == 'wrong-path' else 'sha256'] = '/tmp/wrong-path' if value == 'wrong-path' else fixture_sha(value)
    check(key + ' exact descriptor refuses substitution', False, lambda sample=sample: g['validate_parameters'](sample))


def no_pending_reads_or_outputs():
    paths = []
    def read(path):
        paths.append(str(path))
        assert path == H / 'PARAMETERS.pending.json', 'pending validation read beyond parameter file'
        return pending_raw
    def forbidden(*args, **kwargs):
        raise AssertionError('pending validation attempted generated output or filesystem probe')
    with patch.object(sys, 'argv', ['build-v7.py', '--parameters-path', str(H / 'PARAMETERS.pending.json'),
                                    '--parameters-sha256', hashlib.sha256(pending_raw).hexdigest()]), \
            patch.object(Path, 'read_bytes', read), patch.object(Path, 'open', forbidden), \
            patch.object(Path, 'exists', forbidden), patch.object(Path, 'is_symlink', forbidden):
        try:
            g['main']()
        except ValueError:
            assert paths == [str(H / 'PARAMETERS.pending.json')]
            return
    raise AssertionError('pending parameter CLI accepted')


check('pending CLI refuses before binding/review read, filesystem probe, or write', True, no_pending_reads_or_outputs)
binding = dict.fromkeys(g['BINDING_FIELDS'])
binding.update(schema='persistent_string_promotion_v8_boundary_bindings_v1', issuer='root',
               recorded_utc='2030-01-01T00:00:01+00:00',
               input_refs={str(g['R'] / 'fictional-a'): fixture_sha('a'), str(g['R'] / 'fictional-b'): fixture_sha('b')},
               proof_acceptance=False, full_port_complete=False)
selection = {'schema': 'persistent_string_promotion_boundary_selection_root_draft_review_v7',
             'issuer': 'root', 'recorded_utc': '2030-01-01T00:00:02+00:00',
             'binding': parameters['binding'],
             'independent_review': {'path': str(g['SELECTION_PEER']), 'sha256': fixture_sha('selection-peer')},
             'input_count': 2, 'total_input_bytes_stat_only': 13, 'post_disposition_command_jobs': 7,
             'declared_worker_groups': 467, 'declared_control_pids': 42,
             'all_writers_must_be_quiescent_during_physical_capture': True}
for key in ('actual_complete_closure_verified', 'all_original_payloads_reread', 'actual_full_preparation_accepted',
            'gate_issued', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'):
    selection[key] = False
materializer_review = {'schema': 'persistent_string_promotion_boundary_builder_root_source_review_v6',
                       'issuer': 'root', 'source_review_passed': True, 'blocking_findings': [],
                       'source': parameters['materializer'], 'checked_files': {str(g['MATERIALIZER']): g['MATERIALIZER_SHA']},
                       'output_generation': g['DEST'].name, 'recorded_utc': '2030-01-01T00:00:00+00:00'}
for key in ('execution_authorization', 'actual_full_preparation_accepted', 'gate_issued',
            'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'):
    materializer_review[key] = False
check('fictional reviewed metadata accepts without dereferencing input map', True,
      lambda: g['validate_metadata'](parameters, binding, selection, materializer_review))
for key, value in (('input_count', 3), ('input_count', 2.0), ('total_input_bytes_stat_only', 14),
                   ('post_disposition_command_jobs', 6), ('declared_worker_groups', 466),
                   ('declared_control_pids', 41), ('declared_control_pids', 42.0),
                   ('all_writers_must_be_quiescent_during_physical_capture', False),
                   ('actual_full_preparation_accepted', True), ('recorded_utc', '2029-01-01T00:00:00+00:00')):
    sample = copy.deepcopy(selection)
    sample[key] = value
    check('selection ' + key + ' alteration refuses ' + repr(value), False,
          lambda sample=sample: g['validate_metadata'](parameters, binding, sample, materializer_review))
for key, value in (('source_review_passed', False), ('blocking_findings', ['fictional finding']),
                   ('checked_files', {}), ('output_generation', 'wrong-generation'),
                   ('recorded_utc', '2031-01-01T00:00:00+00:00'), ('proof_acceptance', True)):
    sample = copy.deepcopy(materializer_review)
    sample[key] = value
    check('materializer ' + key + ' alteration refuses', False,
          lambda sample=sample: g['validate_metadata'](parameters, binding, selection, sample))

source = baselines['prepare.py'].decode()
generated, conservation = g['generate_source'](source, parameters)
check('in-memory successor changes only 8 assignments and conserves 25 definitions', True,
      lambda: good(len(conservation['changed_assignments']) == 8
                   and len(conservation['unchanged_functions_and_class']) == 25
                   and conservation['all_function_and_class_bytes_unchanged'] is True
                   and conservation['all_other_module_AST_unchanged'] is True, 'conservation report'))
check('generated source parses without import or invocation', True, lambda: ast.parse(generated))
check('pending values cannot generate source', False, lambda: g['generate_source'](source, pending))
check('missing exact assignment refuses', False,
      lambda: g['generate_source'](source.replace('EXPECTED_FILES = 7570;', ''), parameters))
check('duplicate exact assignment refuses', False,
      lambda: g['generate_source'](source + '\nEXPECTED_FILES = 7570\n', parameters))
source_ref = {'path': str(g['SELF']), 'sha256': hashlib.sha256(generated.encode()).hexdigest()}
templates = tuple(g['strict_json'](baselines[name]) for name in
                  ('command-template.json', 'root-request-template.json', 'terminal-collection-contract.json'))
command, request, terminal = g['derive_templates'](source_ref, parameters, *templates)
check('loader byte string and command flags remain exact', True,
      lambda: good(command['argv'][:5] == templates[0]['argv'][:5], 'unchanged loader'))
check('nine arguments retain duplicate source hash and final null', True,
      lambda: good(len(command['argv']) == 9 and command['argv'][5:8] ==
                   [source_ref['path'], source_ref['sha256'], source_ref['sha256']]
                   and command['argv'][8] is None, 'source handoff'))
check('runtime request remains unissued ten-field schema with unresolved runner review', True,
      lambda: good(set(request) == set(templates[1]) and len(request) == 10
                   and request['issued_utc'] is None and request['runner_root_source_review']['sha256'] is None,
                   'request remains unissued'))
check('terminal contract changes only collection and outcome paths', True,
      lambda: good({k: v for k, v in terminal.items() if k not in ('collection_path', 'outcome_path')}
                   == {k: v for k, v in templates[2].items() if k not in ('collection_path', 'outcome_path')},
                   'terminal contract unchanged'))
check('new attempt, collection and outputs use fixed fresh generation names', True,
      lambda: good(command['root_request_path'] == str(g['REQUEST']) and terminal['collection_path'] == str(g['COLLECTION'])
                   and terminal['outcome_path'] == str(g['ATTEMPT'] / 'outcome.json')
                   and g['DEST'].name.endswith('-v6'), 'fresh fixed paths'))
for raw in (b'{"x":1,"x":2}', b'{"x":NaN}', b'{"x":1e999}'):
    check('strict JSON refuses ' + raw.decode(), False, lambda raw=raw: g['strict_json'](raw))

result = {'schema': 'persistent_string_promotion_capture_v7_generator_fictional_checks_v1',
          'generator': {'path': str(H / 'build-v7.py'), 'sha256': hashlib.sha256(generator_raw).hexdigest()},
          'total': len(cases), 'positive': sum(case['accepted'] for case in cases),
          'refusal': sum(not case['accepted'] for case in cases), 'cases': cases,
          'fictional_hashes_only_in_memory': True, 'generated_capture_source_written': False,
          'actual_binding_or_reviews_read': False, 'bound_payloads_read_or_statted': False,
          'actual_prepare_capture_acceptance_process_or_toolchain_calls': False,
          'proof_acceptance': False, 'full_port_complete': False}
with (H / 'generator-fictional-results.json').open('xb') as stream:
    stream.write((json.dumps(result, indent=2, sort_keys=True) + '\n').encode())
print(json.dumps({key: value for key, value in result.items() if key != 'cases'}, sort_keys=True))
