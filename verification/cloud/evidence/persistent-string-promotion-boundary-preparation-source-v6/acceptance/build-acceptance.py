"""Generate only an inert acceptance-helper candidate from a pinned baseline.

The candidate is top-level executable source, so this generator and its tests
parse it but never import or run it. Runtime capture artifacts are not read.
"""
import argparse
import ast
import copy
import hashlib
import json
from pathlib import Path
import re

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'persistent-string-promotion-boundary-preparation-source-v6/acceptance'
BASELINE = E / 'persistent-string-promotion-boundary-preparation-root-launch-v6/confirm-preparation.py'
BASELINE_SHA = 'c7424176f153f92ae4f2c678dbb45cb12784ccc9168ce12d8cfddf8fa932709a'
CAPTURE_SOURCE = E / 'persistent-string-promotion-boundary-preparation-source-v6'
BINDING = E / 'persistent-string-promotion-boundary-selection-v7-draft/boundary-bindings.draft.json'
SELECTED_HISTORY = E / 'persistent-string-promotion-boundary-selection-v7-draft/history-selection.json'
CONTRACT = E / 'persistent-string-promotion-boundary-preparation-acceptance-contract-v7.json'
CONTRACT_SHA = 'f283b7bcb1758d04bdf91f05b6483842cce416a0492d85058abd04c99a2b4e0c'
FIELDS = set('schema command_template terminal_contract binding selected_history input_count input_bytes post_disposition_sessions leader_count control_count actual_root_request actual_tool_terminal_collection actual_outcome execution_authorization proof_acceptance full_port_complete'.split())


def need(value, message):
    if not value:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()


def descriptor(value, path=None):
    need(type(value) is dict and set(value) == {'path', 'sha256'}, 'exact descriptor fields')
    p = value['path']
    need(type(p) is str and p.startswith('/') and str(Path(p)) == p
         and '\x00' not in p and '\\' not in p
         and all(x not in ('', '.', '..', '.env') and not x.endswith('.env')
                 for x in p[1:].split('/')), 'canonical explicit path')
    if path is not None:
        need(p == str(path), 'exact fixed descriptor path')
    need(type(value['sha256']) is str and re.fullmatch('[0-9a-f]{64}', value['sha256']), 'concrete full SHA256')
    return value


def validate_parameters(parameters):
    need(type(parameters) is dict and set(parameters) == FIELDS, 'exact parameter fields')
    need(parameters['schema'] == 'persistent_string_promotion_capture_v6_acceptance_parameters_v1', 'parameter schema')
    for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
        need(parameters[key] is False, 'inert source parameters: ' + key)
    for key in ('actual_root_request', 'actual_tool_terminal_collection', 'actual_outcome'):
        need(parameters[key] is None, 'actual artifacts remain unissued: ' + key)
    descriptor(parameters['command_template'], CAPTURE_SOURCE / 'command-template.json')
    descriptor(parameters['terminal_contract'], CAPTURE_SOURCE / 'terminal-collection-contract.json')
    descriptor(parameters['binding'], BINDING)
    descriptor(parameters['selected_history'], SELECTED_HISTORY)
    for key, maximum in (('input_count', 8192), ('input_bytes', 2 * 2**30)):
        need(type(parameters[key]) is int and 0 < parameters[key] <= maximum, 'concrete bounded ' + key)
    need(type(parameters['leader_count']) is int and parameters['leader_count'] == 467,
         'exact selected leader count')
    need(type(parameters['control_count']) is int and parameters['control_count'] == 42,
         'exact selected control count')
    sessions = parameters['post_disposition_sessions']
    need(type(sessions) is list and sessions and all(type(x) is int and x > 0 for x in sessions)
         and sessions == [35992, 46479, 64642, 72360, 73700, 87689],
         'exact sorted six-session vector; null job retained only in history')
    return parameters


def replacements(parameters):
    validate_parameters(parameters)
    return {
        'persistent-string-promotion-boundary-preparation-root-launch-v6': 'persistent-string-promotion-boundary-preparation-root-launch-v7',
        'persistent-string-promotion-boundary-preparation-v6': 'persistent-string-promotion-boundary-preparation-v7',
        'persistent-string-promotion-boundary-preparation-source-v5': 'persistent-string-promotion-boundary-preparation-source-v6',
        'persistent-string-promotion-boundary-bindings-v5': 'persistent-string-promotion-boundary-bindings-v6',
        'persistent-string-promotion-boundary-preparation-root-disposition-v6.json': 'persistent-string-promotion-boundary-preparation-root-disposition-v7.json',
        '99354105f8c5216422f5dbc8c95a55bbf45d1979d5723307ee91babf3dd239a8': parameters['command_template']['sha256'],
        '437f21504fd25679bbfaa22cd379483783585f8ca8ee218d14e290b46fd55ae3': parameters['terminal_contract']['sha256'],
        'persistent-string-promotion-boundary-selection-v6/boundary-bindings.draft.json': str(BINDING.relative_to(E)),
        '6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad': parameters['binding']['sha256'],
        'persistent-string-promotion-boundary-selection-v6/history-selection.json': str(Path(parameters['selected_history']['path']).relative_to(E)),
        '2c49fba2379ecb0fddd16b1152cf7fb6d1b7626cc3b2abba4828363780a7df71': parameters['selected_history']['sha256'],
        'persistent-string-promotion-boundary-preparation-acceptance-contract-v6.json': CONTRACT.name,
        '9e9adc8f9adab415c1af9b815cd65954ed4ba7e34f3335fe6baa01c1eed7967f': CONTRACT_SHA,
        'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json': 'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json',
        4406: parameters['input_count'],
        1447178310: parameters['input_bytes'],
        4407: parameters['input_count'] + 1,
        351: parameters['leader_count'],
        33: parameters['control_count'],
    }


def generate_source(source, parameters):
    """Return source and exact syntactic delta; no source execution or writes."""
    need(digest(source.encode()) == BASELINE_SHA, 'exact frozen helper baseline')
    values = replacements(parameters)
    before = ast.parse(source)
    raw = source.encode()
    offsets = [0]
    for line in raw.splitlines(keepends=True):
        offsets.append(offsets[-1] + len(line))
    changes = []
    hits = {key: 0 for key in values}
    session_hits = 0
    for node in ast.walk(before):
        replacement = None
        if isinstance(node, ast.Constant) and type(node.value) in (str, int) and node.value in values:
            hits[node.value] += 1
            replacement = repr(values[node.value])
            label = repr(node.value)
        elif (isinstance(node, ast.List) and all(isinstance(item, ast.Constant) for item in node.elts)
                and [item.value for item in node.elts] == [35992, 46479, 72360, 87689]):
            session_hits += 1
            replacement = repr(parameters['post_disposition_sessions'])
            label = 'exact post-disposition session vector'
        if replacement is not None:
            changes.append((offsets[node.lineno - 1] + node.col_offset,
                            offsets[node.end_lineno - 1] + node.end_col_offset,
                            replacement, label, node.lineno))
    expected_hits = {key: (4 if key in (4406, 1447178310) else
                           2 if key == 'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json' else 1)
                     for key in values}
    need(hits == expected_hits and session_hits == 1, 'closed exact baseline literal census')
    for first, last, replacement, _, _ in sorted(changes, reverse=True):
        raw = raw[:first] + replacement.encode() + raw[last:]
    result = raw.decode()
    after = ast.parse(result)
    class Expected(ast.NodeTransformer):
        def visit_Constant(self, node):
            if type(node.value) in (str, int) and node.value in values:
                node.value = values[node.value]
            return node
        def visit_List(self, node):
            if all(isinstance(item, ast.Constant) for item in node.elts) and [item.value for item in node.elts] == [35992, 46479, 72360, 87689]:
                node.elts = [ast.Constant(value=x) for x in parameters['post_disposition_sessions']]
                return node
            return self.generic_visit(node)
    need(ast.dump(Expected().visit(copy.deepcopy(before)), include_attributes=False)
         == ast.dump(after, include_attributes=False), 'only exact literal AST delta')
    def definitions(tree, text):
        return {node.name: (ast.dump(node, include_attributes=False), ast.get_source_segment(text, node))
                for node in tree.body if isinstance(node, ast.FunctionDef)}
    conserved = definitions(before, source)
    need(conserved == definitions(after, result) and len(conserved) == 4, 'all four function bytes and AST unchanged')
    conservation = {
        'schema': 'persistent_string_promotion_capture_v6_acceptance_conservation_v1',
        'unchanged_functions': list(conserved), 'function_bytes_and_AST_unchanged': True,
        'literal_replacements': [{'baseline_literal': label, 'line': line, 'replacement_expression': replacement}
                                 for _, _, replacement, label, line in sorted(changes)],
        'literal_replacement_count': len(changes), 'all_other_AST_unchanged': True,
        'actual_capture_or_acceptance_executed': False, 'proof_acceptance': False, 'full_port_complete': False,
    }
    return result, conservation


def validate_metadata(parameters, command, terminal, binding, history, contract):
    validate_parameters(parameters)
    need(command['schema'] == 'persistent_string_promotion_boundary_preparation_command_template_v1'
         and len(command['argv']) == 9 and command['argv'][8] is None
         and command['argv'][5] == str(CAPTURE_SOURCE / 'prepare.py')
         and command['argv'][6] == command['argv'][7], 'exact inert capture handoff')
    for key in ('actual_command_request', 'actual_root_request', 'actual_tool_terminal_collection'):
        need(command[key] is None, 'unissued source template')
    need(terminal['poll_fields'] == ['tool', 'arguments', 'tool_result', 'recorded_utc'], 'timed poll wrapper contract')
    need(terminal['collection_path'] == str(E / 'persistent-string-promotion-boundary-preparation-root-launch-v7/tool-terminal-collection.json'), 'exact fresh collection')
    need(binding['schema'] == 'persistent_string_promotion_v8_boundary_bindings_v1'
         and len(binding['input_refs']) == parameters['input_count'], 'exact declared input count')
    need(type(history['leaders']) is list and len(history['leaders']) == parameters['leader_count'], 'exact selected leader count')
    need(type(history['control_pids']) is list and len(history['control_pids']) == parameters['control_count']
         and history['control_pids'] == sorted(binding['all_known_control_pids']), 'exact selected control vector')
    need(history['binding'] == parameters['binding']
         and history['post_disposition_sessions'] == parameters['post_disposition_sessions']
         and history['jobs'] == binding['post_disposition_jobs'], 'exact selected history binding, sessions, and jobs')
    need(contract['future_record_schema'] == 'persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'
         and contract['future_record_path'] == str(C / 'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json'), 'acceptance schema and fresh path')
    for value in (command, terminal, binding, history, contract):
        need(value['proof_acceptance'] is False and value['full_port_complete'] is False, 'no proof authority')


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--parameters-path', required=True)
    parser.add_argument('--parameters-sha256', required=True)
    args = parser.parse_args()
    parameter_ref = descriptor({'path': args.parameters_path, 'sha256': args.parameters_sha256})
    need(Path(parameter_ref['path']).parent == H, 'parameters in owned source packet')
    reads = []
    def read(value):
        descriptor(value)
        raw = Path(value['path']).read_bytes()
        need(digest(raw) == value['sha256'], 'exact source or finite metadata hash')
        reads.append(value)
        return raw
    parameters = json.loads(read(parameter_ref))
    validate_parameters(parameters)
    command, terminal, binding, history = [json.loads(read(parameters[key]))
                                           for key in ('command_template', 'terminal_contract', 'binding', 'selected_history')]
    contract = json.loads(read({'path': str(CONTRACT), 'sha256': CONTRACT_SHA}))
    validate_metadata(parameters, command, terminal, binding, history, contract)
    source = read({'path': str(BASELINE), 'sha256': BASELINE_SHA}).decode()
    generated, conservation = generate_source(source, parameters)
    payloads = {'confirm-preparation.candidate.py': generated.encode(),
                'conservation.json': encode(conservation), 'source-metadata-reads.json': encode(reads)}
    refs = {name: {'path': str(H / name), 'sha256': digest(raw)} for name, raw in payloads.items()}
    result = {'schema': 'persistent_string_promotion_capture_v6_acceptance_source_generation_v1',
              'parameters': parameter_ref, 'candidate': refs['confirm-preparation.candidate.py'],
              'future_helper_path': str(E / 'persistent-string-promotion-boundary-preparation-root-launch-v7/confirm-preparation.py'),
              'conservation': refs['conservation.json'], 'source_metadata_reads': refs['source-metadata-reads.json'],
              'contract': {'path': str(CONTRACT), 'sha256': CONTRACT_SHA},
              'actual_capture_or_acceptance_executed': False, 'actual_artifacts_read': False,
              'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
    payloads['source-generation.json'] = encode(result)
    for name in payloads:
        need(not (H / name).exists() and not (H / name).is_symlink(), 'exclusive source output')
    for name, raw in payloads.items():
        with (H / name).open('xb') as stream:
            stream.write(raw)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
