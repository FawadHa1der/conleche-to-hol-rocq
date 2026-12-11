"""Inert capture-source generator; reads only explicitly pinned source/metadata.

This module never imports or invokes capture, materialization, process scans,
proofs, compiler tools, or the generated command. Complete parameters are a
source-generation prerequisite, not execution authority.
"""
import argparse
import ast
import copy
import datetime
import hashlib
import json
import math
from pathlib import Path
import re

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'persistent-string-promotion-boundary-preparation-source-v6'
OLD = E / 'persistent-string-promotion-boundary-preparation-source-v5'
SELF = H / 'prepare.py'
ATTEMPT = E / 'persistent-string-promotion-boundary-preparation-v7'
DEST = E / 'persistent-string-promotion-boundary-bindings-v6'
REQUEST = C / 'persistent-string-promotion-boundary-preparation-root-disposition-v7.json'
RUNNER_REVIEW = C / 'persistent-string-promotion-boundary-preparation-root-source-review-v6.json'
BINDING = E / 'persistent-string-promotion-boundary-selection-v7-draft/boundary-bindings.draft.json'
SELECTION_REVIEW = C / 'persistent-string-promotion-boundary-selection-root-draft-review-v6.json'
SELECTION_PEER = C / 'persistent-string-promotion-boundary-selection-independent-review-v7.json'
MATERIALIZER = E / 'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py'
MATERIALIZER_SHA = 'ad1f2a7f47a02e1a6823122e16c463c037ca4bc730fd9c91b0ef1138e47f25cd'
MATERIALIZER_REVIEW = C / 'persistent-string-promotion-boundary-builder-root-source-review-v6.json'
COLLECTION = E / 'persistent-string-promotion-boundary-preparation-root-launch-v7/tool-terminal-collection.json'
BASELINES = {
    'prepare.py': '17f8d48185a01286518361aea1582f75400b313fea87ccf208e636fa0143806e',
    'command-template.json': '99354105f8c5216422f5dbc8c95a55bbf45d1979d5723307ee91babf3dd239a8',
    'root-request-template.json': 'c87cf7df0542399d51f02259cb80920dee9dd95839043c1a5b5c52a3303cc2c3',
    'terminal-collection-contract.json': '437f21504fd25679bbfaa22cd379483783585f8ca8ee218d14e290b46fd55ae3',
}
PARAMETER_FIELDS = set('schema binding selection_root_review materializer materializer_root_review expected_input_count expected_input_bytes execution_authorization proof_acceptance full_port_complete'.split())
BINDING_FIELDS = set('schema issuer recorded_utc input_refs auditor_bundle post_disposition_jobs all_jobs_since_disposition_listed all_command_receipts_listed all_known_control_pids preservation_session verification_session preservation_manifest verification_result parts_manifest archive_representation proof_acceptance full_port_complete'.split())


def need(value, message):
    if not value:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, 'duplicate JSON key')
            result[key] = value
        return result
    def reject(value):
        raise ValueError('nonfinite JSON constant')
    def floating(value):
        result = float(value)
        need(math.isfinite(result), 'nonfinite JSON float')
        return result
    return json.loads(raw.decode('utf-8'), object_pairs_hook=pairs, parse_constant=reject, parse_float=floating)


def sha(value):
    need(type(value) is str and re.fullmatch('[0-9a-f]{64}', value), 'concrete full SHA256 required')
    return value


def descriptor(value, path=None):
    need(type(value) is dict and set(value) == {'path', 'sha256'}, 'exact descriptor fields')
    p = value['path']
    need(type(p) is str and p.startswith('/') and str(Path(p)) == p
         and '\x00' not in p and '\\' not in p
         and all(part not in ('', '.', '..', '.env') and not part.endswith('.env')
                 for part in p[1:].split('/')), 'canonical explicit descriptor path')
    if path is not None:
        need(p == str(path), 'exact fixed descriptor path')
    sha(value['sha256'])
    return value


def no_authority(value, fields=('execution_authorization', 'proof_acceptance', 'full_port_complete')):
    for field in fields:
        need(value.get(field) is False, 'no authority: ' + field)


def validate_parameters(parameters):
    need(type(parameters) is dict and set(parameters) == PARAMETER_FIELDS, 'exact parameter fields')
    need(parameters['schema'] == 'persistent_string_promotion_capture_v6_source_parameters_v1', 'parameter schema')
    no_authority(parameters)
    for key, path in (('binding', BINDING), ('selection_root_review', SELECTION_REVIEW),
                      ('materializer', MATERIALIZER), ('materializer_root_review', MATERIALIZER_REVIEW)):
        descriptor(parameters[key], path)
    need(parameters['materializer']['sha256'] == MATERIALIZER_SHA, 'exact final MAT6 source')
    count = parameters['expected_input_count']
    total = parameters['expected_input_bytes']
    need(type(count) is int and 0 < count <= 8192, 'concrete selected input count within cap')
    need(type(total) is int and 0 < total <= 2 * 2**30, 'concrete selected byte census within cap')
    return parameters


def time(value):
    need(type(value) is str, 'UTC timestamp text')
    result = datetime.datetime.fromisoformat(value)
    need(result.utcoffset() == datetime.timedelta(0), 'UTC timestamp offset')
    return result


def validate_metadata(parameters, binding, selection_review, materializer_review):
    """Validate retained metadata in memory; never dereference its input map."""
    validate_parameters(parameters)
    need(type(binding) is dict and set(binding) == BINDING_FIELDS, 'exact 17-field binding')
    need(binding['schema'] == 'persistent_string_promotion_v8_boundary_bindings_v1'
         and binding['issuer'] == 'root', 'root binding schema')
    no_authority(binding, ('proof_acceptance', 'full_port_complete'))
    refs = binding['input_refs']
    need(type(refs) is dict and len(refs) == parameters['expected_input_count'], 'binding exact declared count')
    for path, value in refs.items():
        descriptor({'path': path, 'sha256': value})
    need(selection_review['schema'] == 'persistent_string_promotion_boundary_selection_root_draft_review_v6'
         and selection_review['issuer'] == 'root', 'root selection review schema')
    need(selection_review['binding'] == parameters['binding'], 'root selection exact binding')
    descriptor(selection_review['independent_review'], SELECTION_PEER)
    need(type(selection_review['input_count']) is int and type(selection_review['total_input_bytes_stat_only']) is int
         and selection_review['input_count'] == parameters['expected_input_count']
         and selection_review['total_input_bytes_stat_only'] == parameters['expected_input_bytes'],
         'root reviewed count and stat-only byte census')
    need(all(type(selection_review[key]) is int and selection_review[key] == expected for key, expected in
             (('post_disposition_command_jobs', 7), ('declared_worker_groups', 467), ('declared_control_pids', 42))),
         'reviewed complete seven-job history census')
    need(selection_review['all_writers_must_be_quiescent_during_physical_capture'] is True,
         'capture quiescence remains required')
    no_authority(selection_review, ('actual_complete_closure_verified', 'all_original_payloads_reread',
                                    'actual_full_preparation_accepted', 'gate_issued',
                                    'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'))
    need(materializer_review['schema'] == 'persistent_string_promotion_boundary_builder_root_source_review_v6'
         and materializer_review['issuer'] == 'root' and materializer_review['source_review_passed'] is True
         and materializer_review['blocking_findings'] == [], 'MAT6 root source clearance')
    need(materializer_review['source'] == parameters['materializer']
         and materializer_review['checked_files'].get(str(MATERIALIZER)) == MATERIALIZER_SHA,
         'MAT6 exact reviewed final source')
    need(materializer_review['output_generation'] == DEST.name, 'MAT6 exact output generation')
    no_authority(materializer_review, ('execution_authorization', 'actual_full_preparation_accepted',
                                       'gate_issued', 'compiler_launch_authorized',
                                       'proof_acceptance', 'full_port_complete'))
    need(time(materializer_review['recorded_utc']) <= time(binding['recorded_utc'])
         <= time(selection_review['recorded_utc']), 'final selection follows MAT6 root clearance')


def replacements(parameters):
    validate_parameters(parameters)
    return {
        'SELF': "E/'persistent-string-promotion-boundary-preparation-source-v6/prepare.py'",
        'ATTEMPT': "E/'persistent-string-promotion-boundary-preparation-v7'",
        'DEST': "E/'persistent-string-promotion-boundary-bindings-v6'",
        'REQUEST': "C/'persistent-string-promotion-boundary-preparation-root-disposition-v7.json'",
        'RUNNER_REVIEW': "C/'persistent-string-promotion-boundary-preparation-root-source-review-v6.json'",
        'BINDING': "E/'persistent-string-promotion-boundary-selection-v7-draft/boundary-bindings.draft.json'",
        'BINDING_SHA': repr(parameters['binding']['sha256']),
        'MATERIALIZER': "E/'persistent-string-promotion-boundary-builder-source-v6/materialize_boundary.py'",
        'MATERIALIZER_SHA': repr(MATERIALIZER_SHA),
        'MATERIALIZER_REVIEW': "C/'persistent-string-promotion-boundary-builder-root-source-review-v6.json'",
        'MATERIALIZER_REVIEW_SHA': repr(parameters['materializer_root_review']['sha256']),
        'EXPECTED_FILES': repr(parameters['expected_input_count']),
        'EXPECTED_BYTES': repr(parameters['expected_input_bytes']),
    }


def set_constants(source, values):
    raw = source.encode()
    lines = raw.splitlines(keepends=True)
    offsets = [0]
    for line in lines:
        offsets.append(offsets[-1] + len(line))
    changes = []
    for node in ast.parse(source).body:
        if (isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id in values):
            changes.append((offsets[node.lineno - 1] + node.col_offset,
                            offsets[node.end_lineno - 1] + node.end_col_offset, node.targets[0].id))
    need(len(changes) == len(values) and {name for _, _, name in changes} == set(values), 'unique replacement assignments')
    for first, last, name in sorted(changes, reverse=True):
        raw = raw[:first] + (name + ' = ' + values[name]).encode() + raw[last:]
    result = raw.decode()
    selected = {node.targets[0].id: node for node in ast.parse(result).body
                if isinstance(node, ast.Assign) and len(node.targets) == 1
                and isinstance(node.targets[0], ast.Name) and node.targets[0].id in values}
    need(set(selected) == set(values), 'replacement assignment census')
    for name, node in selected.items():
        need(ast.dump(node.value, include_attributes=False)
             == ast.dump(ast.parse(values[name], mode='eval').body, include_attributes=False), 'exact replacement AST')
    return result


def generate_source(source, parameters):
    """Pure transformation; fictional tests keep the returned string in memory."""
    values = replacements(parameters)
    need(len(values) == 13, 'exact thirteen assignment changes')
    result = set_constants(source, values)
    before = ast.parse(source)
    after = ast.parse(result)
    def definitions(tree, text):
        return {node.name: (ast.dump(node, include_attributes=False), ast.get_source_segment(text, node))
                for node in tree.body if isinstance(node, (ast.FunctionDef, ast.ClassDef))}
    names = definitions(before, source)
    need(names == definitions(after, result) and len(names) == 25, 'all 25 definitions and their bytes conserved')
    def remainder(tree):
        return [ast.dump(node, include_attributes=False) for node in tree.body
                if not (isinstance(node, ast.Assign) and len(node.targets) == 1
                        and isinstance(node.targets[0], ast.Name) and node.targets[0].id in values)]
    need(remainder(before) == remainder(after), 'all other module AST conserved')
    conservation = {
        'schema': 'persistent_string_promotion_capture_v6_source_conservation_v1',
        'changed_assignments': list(values), 'unchanged_functions_and_class': list(names),
        'all_function_and_class_bytes_unchanged': True, 'all_other_module_AST_unchanged': True,
        'binding_payload_or_runtime_inputs_opened': False, 'actual_prepare_or_capture_executed': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    return result, conservation


def derive_templates(source_ref, parameters, command, request, terminal):
    validate_parameters(parameters)
    command, request, terminal = copy.deepcopy((command, request, terminal))
    need(len(command['argv']) == 9 and command['argv'][8] is None, 'nine-argument source-handoff command')
    no_authority(command)
    command['argv'][5:8] = [source_ref['path'], source_ref['sha256'], source_ref['sha256']]
    command['root_request_path'] = str(REQUEST)
    need(all(command[key] is None for key in ('actual_command_request', 'actual_root_request',
                                             'actual_tool_terminal_collection')), 'command remains inert')
    request.update(source=source_ref, binding=parameters['binding'], materializer=parameters['materializer'],
                   materializer_root_source_review=parameters['materializer_root_review'],
                   runner_root_source_review={'path': str(RUNNER_REVIEW), 'sha256': None})
    need(request['issued_utc'] is None, 'root request remains unissued')
    no_authority(request, ('proof_acceptance', 'full_port_complete'))
    terminal['collection_path'] = str(COLLECTION)
    terminal['outcome_path'] = str(ATTEMPT / 'outcome.json')
    need(terminal['poll_fields'] == ['tool', 'arguments', 'tool_result', 'recorded_utc'], 'timed poll wrappers conserved')
    no_authority(terminal)
    return command, request, terminal


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--parameters-path', required=True)
    parser.add_argument('--parameters-sha256', required=True)
    args = parser.parse_args()
    parameter_ref = descriptor({'path': args.parameters_path, 'sha256': args.parameters_sha256})
    need(Path(parameter_ref['path']).parent == H, 'parameters belong to owned source packet')
    reads = []
    def read(value):
        descriptor(value)
        raw = Path(value['path']).read_bytes()
        need(digest(raw) == value['sha256'], 'exact source or retained metadata hash: ' + value['path'])
        reads.append(value)
        return raw
    parameters = strict_json(read(parameter_ref))
    validate_parameters(parameters)  # Refuse pending values before opening binding/reviews or writing source.
    binding, selection_review, materializer_review = (
        strict_json(read(parameters[key])) for key in ('binding', 'selection_root_review', 'materializer_root_review'))
    validate_metadata(parameters, binding, selection_review, materializer_review)
    materializer_raw = read(parameters['materializer'])
    ast.parse(materializer_raw)
    baseline = {name: read({'path': str(OLD / name), 'sha256': expected})
                for name, expected in BASELINES.items()}
    source, conservation = generate_source(baseline['prepare.py'].decode(), parameters)
    source_ref = {'path': str(SELF), 'sha256': digest(source.encode())}
    command, request, terminal = derive_templates(source_ref, parameters, *(strict_json(baseline[name])
                                                  for name in ('command-template.json', 'root-request-template.json',
                                                               'terminal-collection-contract.json')))
    payloads = {'prepare.py': source.encode(), 'command-template.json': encode(command),
                'root-request-template.json': encode(request), 'terminal-collection-contract.json': encode(terminal),
                'conservation.json': encode(conservation), 'source-metadata-reads.json': encode(reads)}
    refs = {name: {'path': str(H / name), 'sha256': digest(raw)} for name, raw in payloads.items()}
    result = {
        'schema': 'persistent_string_promotion_capture_v6_source_generation_v1',
        'parameters': parameter_ref, 'source': source_ref, 'command_template': refs['command-template.json'],
        'root_request_template': refs['root-request-template.json'], 'terminal_contract': refs['terminal-collection-contract.json'],
        'conservation': refs['conservation.json'], 'metadata_reads': refs['source-metadata-reads.json'],
        'binding': parameters['binding'], 'selection_root_review': parameters['selection_root_review'],
        'selection_review_is_generation_evidence_not_runtime_request_field': True,
        'expected_input_count': parameters['expected_input_count'], 'expected_input_bytes': parameters['expected_input_bytes'],
        'materializer': parameters['materializer'], 'materializer_root_source_review': parameters['materializer_root_review'],
        'actual_prepare_or_capture_executed': False, 'binding_input_payloads_opened': False,
        'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
    }
    payloads['source-generation.json'] = encode(result)
    for name in payloads:
        need(not (H / name).exists() and not (H / name).is_symlink(), 'exclusive source output: ' + name)
    for name, raw in payloads.items():
        with (H / name).open('xb') as stream:
            stream.write(raw)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
