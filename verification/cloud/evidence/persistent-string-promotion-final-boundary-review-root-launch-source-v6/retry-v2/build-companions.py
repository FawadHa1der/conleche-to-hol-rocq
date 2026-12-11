"""Source-only successor for the boundary root launch helpers.

Both baseline helpers execute at module scope. Parse and transform them only;
never import, invoke, or evaluate their top-level statements here.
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
H = E / 'persistent-string-promotion-final-boundary-review-root-launch-source-v6/retry-v2'
OLD = E / 'persistent-string-promotion-final-boundary-review-root-launch-v5'
FUTURE = E / 'persistent-string-promotion-final-boundary-review-root-launch-v6'
DRIVER = E / 'persistent-string-promotion-final-boundary-review-source-v4'
BASELINES = {
    'issue-capsule.py': 'b5a5586c2eeb7b115f0600e71b2a81729104d46d594597364db799eb5b3f588c',
    'confirm-boundary.py': '6914faa93bdc16ea38e598051be537a58c6663f4bbde9b5531ac7c70aeee10ec',
}
# An entry is (old relative path, old digest, future fixed path or None).
REFERENCES = {
    'binding': ('persistent-string-promotion-boundary-selection-v6/boundary-bindings.draft.json',
                '6dda92aceb32de000ba451828f85c5744c78afa5d6139f29a8d7d01ac59617ad', E / 'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json'),
    'preparation_result': ('persistent-string-promotion-boundary-bindings-v5/preparation-result.json',
                'c7bbfc09fd9b42119ba50161554c7cafafac150a2997e9f8f58f4064170e33b6',
                E / 'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'),
    'capture_actual_acceptance': ('persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json',
                '3361ae194c096e688605d21829079f1056d663134830f6be52885636fb7b9cb1',
                C / 'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json'),
    'absence_actual_acceptance': ('persistent-string-promotion-final-absence-root-actual-terminal-review-v2.json',
                'cfb1dc98f7420623448142b40095578802046702599060e8fef287b65beb5893',
                C / 'persistent-string-promotion-final-absence-root-actual-terminal-review-v3.json'),
    'boundary_source_root_review': ('persistent-string-promotion-final-boundary-review-root-source-review-v3.json',
                '2293062c9cdaf1e7fad20e1110b94a1240a5634fda5342e988e84ed74f0189a6',
                C / 'persistent-string-promotion-final-boundary-review-root-source-review-v4.json'),
    'capture_source_root_review': ('persistent-string-promotion-boundary-preparation-root-source-review-v5.json',
                '6e63b1402efe838ff14d8384d0c51415a94acecf4f5a7b8aa125d3ffa8052c9c',
                C / 'persistent-string-promotion-boundary-preparation-root-source-review-v7.json'),
    'absence_source_root_review': ('persistent-string-promotion-final-absence-root-source-review-v4.json',
                'a2cf62fd5dadaf73c48ac9b6a4c4cb46ad64558281b1760bfec17669304ae221',
                C / 'persistent-string-promotion-final-absence-root-source-review-v5.json'),
    'writer_source_root_review': ('persistent-string-promotion-gate-materialization-root-source-review-v2.json',
                'cc105cb21b3ac1ab9aede6864c14bc55d49b52e44f229b99ed7681cfb3a7142d',
                C / 'persistent-string-promotion-gate-materialization-root-source-review-v3.json'),
    'capsule_template': ('capsule-template.json', 'b4a2227fabfcaaa901a1daff503a9d010cfb2cdfd312b2ed64b9e9ee2664bbf0',
                DRIVER / 'capsule-template.json'),
    'command_template': ('command-template.json', 'f49d25be030981982a98265c47107474c3cf8e6001ebb02a122486aea3938f31',
                DRIVER / 'command-template.json'),
    'terminal_contract': ('terminal-collection-contract.json', '0e9e9f549f669518378c22a8852c9abe5bdf4e5d034221c0bcd37b9330f09be0',
                DRIVER / 'terminal-collection-contract.json'),
}
FIELDS = {'schema', 'descriptors', 'absence_root_launch_directory', 'execution_authorization', 'proof_acceptance', 'full_port_complete'}


def need(value, message):
    if not value:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()


def canonical_path(value):
    need(type(value) is str and value.startswith(str(C) + '/') and str(Path(value)) == value
         and '\x00' not in value and '\\' not in value
         and all(part not in ('', '.', '..', '.env') and not part.endswith('.env')
                 for part in value[1:].split('/')), 'canonical finite control path')
    return Path(value)


def descriptor(value, fixed=None):
    need(type(value) is dict and set(value) == {'path', 'sha256'}, 'exact descriptor')
    path = canonical_path(value['path'])
    need(fixed is None or path == fixed, 'exact fixed successor descriptor path')
    need(type(value['sha256']) is str and re.fullmatch('[0-9a-f]{64}', value['sha256']), 'concrete full SHA256 required')
    return value


def validate_parameters(parameters):
    need(type(parameters) is dict and set(parameters) == FIELDS, 'exact parameters')
    need(parameters['schema'] == 'persistent_string_promotion_boundary_root_launch_v6_source_parameters_v1', 'parameter schema')
    for key in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
        need(parameters[key] is False, 'inert parameter authority: ' + key)
    refs = parameters['descriptors']
    need(type(refs) is dict and set(refs) == set(REFERENCES), 'exact successor reference set')
    for key, (_, _, fixed) in REFERENCES.items():
        descriptor(refs[key], fixed)
        base = E if key in ('binding', 'preparation_result', 'capsule_template', 'command_template', 'terminal_contract') else C
        need(Path(refs[key]['path']).parent == C if base == C else Path(refs[key]['path']).is_relative_to(E),
             'correct control-reference domain')
    folder = canonical_path(parameters['absence_root_launch_directory'])
    need(folder == E / 'persistent-string-promotion-final-absence-root-launch-v6', 'exact fresh absence launch directory')
    return parameters


def replacements(name, parameters):
    validate_parameters(parameters)
    refs = parameters['descriptors']
    values = {
        'persistent-string-promotion-final-boundary-review-source-v3': DRIVER.name,
        'persistent-string-promotion-final-boundary-review-root-launch-v5': FUTURE.name,
        'persistent-string-promotion-final-boundary-review-root-capsule-v5.json': 'persistent-string-promotion-final-boundary-review-root-capsule-v6.json',
        'persistent-string-promotion-final-boundary-review-v5': 'persistent-string-promotion-final-boundary-review-v6',
        'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v5.json': 'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v6.json',
        REFERENCES['command_template'][1]: refs['command_template']['sha256'],
    }
    if name == 'confirm-boundary.py':
        values[REFERENCES['terminal_contract'][1]] = refs['terminal_contract']['sha256']
        return values
    need(name == 'issue-capsule.py', 'closed baseline source name')
    values.update({
        'persistent-string-promotion-boundary-preparation-root-launch-v6': 'persistent-string-promotion-boundary-preparation-root-launch-v8',
        'persistent-string-promotion-final-absence-root-launch-v5': Path(parameters['absence_root_launch_directory']).name,
        'persistent-string-promotion-boundary-bindings-v5/root-one-shot-gate.json': 'persistent-string-promotion-boundary-bindings-v6/root-one-shot-gate.json',
        'persistent-string-promotion-gate-materialization-v5': 'persistent-string-promotion-gate-materialization-v6',
        'persistent-string-promotion-gate-materialization-root-request-v5.json': 'persistent-string-promotion-gate-materialization-root-request-v6.json',
    })
    for key, (oldpath, oldhash, _) in REFERENCES.items():
        if key == 'terminal_contract':
            continue
        values[oldhash] = refs[key]['sha256']
        if key not in ('command_template', 'capsule_template'):
            base = E if key in ('binding', 'preparation_result') else C
            values[oldpath] = str(Path(refs[key]['path']).relative_to(base))
    return values


def generate_source(name, source, parameters):
    """Pure literal substitution into an exact baseline; does not execute it."""
    need(name in BASELINES and digest(source.encode()) == BASELINES[name], 'exact frozen launch helper')
    values = replacements(name, parameters)
    before = ast.parse(source)
    raw = source.encode()
    offsets = [0]
    for line in raw.splitlines(keepends=True):
        offsets.append(offsets[-1] + len(line))
    changes = []
    hits = {key: 0 for key in values}
    for node in ast.walk(before):
        if isinstance(node, ast.Constant) and type(node.value) is str and node.value in values:
            hits[node.value] += 1
            changes.append((offsets[node.lineno - 1] + node.col_offset,
                            offsets[node.end_lineno - 1] + node.end_col_offset,
                            repr(values[node.value]), node.value, node.lineno))
    need(all(hits.values()), 'every closed replacement must occur in frozen baseline')
    for first, last, expression, _, _ in sorted(changes, reverse=True):
        raw = raw[:first] + expression.encode() + raw[last:]
    result = raw.decode()
    after = ast.parse(result)
    class Expected(ast.NodeTransformer):
        def visit_Constant(self, node):
            if type(node.value) is str and node.value in values:
                node.value = values[node.value]
            return node
    need(ast.dump(Expected().visit(copy.deepcopy(before)), include_attributes=False)
         == ast.dump(after, include_attributes=False), 'only closed explicit literal AST changes')
    def definitions(tree, text):
        return {node.name: (ast.dump(node, include_attributes=False), ast.get_source_segment(text, node))
                for node in tree.body if isinstance(node, ast.FunctionDef)}
    conserved = definitions(before, source)
    need(conserved == definitions(after, result) and len(conserved) == (6 if name == 'issue-capsule.py' else 5),
         'all helper function bytes and AST conserved')
    report = {
        'schema': 'persistent_string_promotion_boundary_root_launch_v6_source_conservation_v1',
        'baseline': {'path': str(OLD / name), 'sha256': BASELINES[name]},
        'unchanged_functions': list(conserved), 'all_function_bytes_and_AST_unchanged': True,
        'all_other_AST_unchanged': True, 'changed_literals': [
            {'baseline_literal': literal, 'replacement_expression': expression, 'line': line}
            for _, _, expression, literal, line in sorted(changes)],
        'literal_count': len(changes), 'root_issuance_or_confirmation_executed': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    return result, report


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--parameters-path', required=True)
    parser.add_argument('--parameters-sha256', required=True)
    args = parser.parse_args()
    parameter_ref = descriptor({'path': args.parameters_path, 'sha256': args.parameters_sha256})
    need(Path(parameter_ref['path']).parent == H, 'owned source parameter file')
    parameters_raw = Path(parameter_ref['path']).read_bytes()
    need(digest(parameters_raw) == parameter_ref['sha256'], 'exact parameter file hash')
    parameters = json.loads(parameters_raw)
    validate_parameters(parameters)  # No baseline read or output on pending parameters.
    payloads = {}
    sources = {}
    for name, expected in BASELINES.items():
        raw = (OLD / name).read_bytes()
        need(digest(raw) == expected, 'exact frozen baseline source')
        source, conservation = generate_source(name, raw.decode(), parameters)
        candidate = name.removesuffix('.py') + '.candidate.py'
        payloads[candidate] = source.encode()
        payloads[name.removesuffix('.py') + '.conservation.json'] = encode(conservation)
        sources[name] = {'path': str(H / candidate), 'sha256': digest(source.encode())}
    report = {
        'schema': 'persistent_string_promotion_boundary_root_launch_v6_source_generation_v1',
        'parameters': parameter_ref, 'candidate_sources': sources, 'future_launch_directory': str(FUTURE),
        'external_control_descriptors_bound_without_dereferencing': parameters['descriptors'],
        'original_payloads_read_or_statted': False, 'actual_preparation_or_scan_or_launch_executed': False,
        'root_issuance_or_confirmation_executed': False, 'execution_authorization': False,
        'proof_acceptance': False, 'full_port_complete': False,
    }
    payloads['source-generation.json'] = encode(report)
    for name in payloads:
        need(not (H / name).exists() and not (H / name).is_symlink(), 'exclusive candidate source output')
    for name, raw in payloads.items():
        with (H / name).open('xb') as stream:
            stream.write(raw)
    print(json.dumps(report, sort_keys=True))


if __name__ == '__main__':
    main()
