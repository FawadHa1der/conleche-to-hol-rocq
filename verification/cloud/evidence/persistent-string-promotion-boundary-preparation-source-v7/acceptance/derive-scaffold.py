"""Additive source-only retry scaffold; writes exclusively in this new packet."""
import ast
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
E = R / 'verification/cloud/evidence'
H = E / 'persistent-string-promotion-boundary-preparation-source-v7/acceptance'
OLD = E / 'persistent-string-promotion-boundary-preparation-source-v6/acceptance'


def read(name, expected):
    raw = (OLD / name).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected
    return raw


def save(name, value):
    raw = value if isinstance(value, bytes) else (json.dumps(value, indent=2, sort_keys=True) + '\n').encode()
    with (H / name).open('xb') as stream:
        stream.write(raw)
    return {'path': str(H / name), 'sha256': hashlib.sha256(raw).hexdigest()}


def replace_definition(source, name, replacement):
    nodes = [node for node in ast.parse(source).body if isinstance(node, ast.FunctionDef) and node.name == name]
    assert len(nodes) == 1
    old = ast.get_source_segment(source, nodes[0])
    assert source.count(old) == 1
    return source.replace(old, replacement.strip())


source = read('build-acceptance.py', '6f5cae709294523ebc1a42386eb77f6940324b0efa311531dafa2b8737dc8565').decode()
for old, new in (
    ('persistent_string_promotion_capture_v6_', 'persistent_string_promotion_capture_v7_'),
    ('persistent-string-promotion-boundary-preparation-source-v6', 'persistent-string-promotion-boundary-preparation-source-v7'),
    ('persistent-string-promotion-boundary-selection-v7-draft', 'persistent-string-promotion-boundary-selection-v8-draft'),
    ('persistent-string-promotion-boundary-preparation-root-launch-v7', 'persistent-string-promotion-boundary-preparation-root-launch-v8'),
    ('persistent-string-promotion-boundary-preparation-acceptance-contract-v7.json', 'persistent-string-promotion-boundary-preparation-acceptance-contract-v8.json'),
    ('c7424176f153f92ae4f2c678dbb45cb12784ccc9168ce12d8cfddf8fa932709a', '49131a557faecde4d07b9def6ad59e22cb491c07ccc342f3666bdf4dff6aa47f'),
    ('f283b7bcb1758d04bdf91f05b6483842cce416a0492d85058abd04c99a2b4e0c', '1a115ef74dc468cf4032004c5cb49a23b790a8990188e2264bb937fc329b8a3d'),
):
    assert old in source
    source = source.replace(old, new)
source = source.replace("BASELINE = E / 'persistent-string-promotion-boundary-preparation-root-launch-v6/confirm-preparation.py'",
                        "BASELINE = E / 'persistent-string-promotion-boundary-preparation-source-v6/acceptance/confirm-preparation.candidate.py'")
source = replace_definition(source, 'replacements', r'''
def replacements(parameters):
    validate_parameters(parameters)
    return {
        'persistent-string-promotion-boundary-preparation-root-launch-v7': 'persistent-string-promotion-boundary-preparation-root-launch-v8',
        'persistent-string-promotion-boundary-preparation-v7': 'persistent-string-promotion-boundary-preparation-v8',
        'persistent-string-promotion-boundary-preparation-source-v6': 'persistent-string-promotion-boundary-preparation-source-v7',
        'persistent-string-promotion-boundary-preparation-root-disposition-v7.json': 'persistent-string-promotion-boundary-preparation-root-disposition-v8.json',
        'b40d35be08ab40643e65c0f2ceeff6b010d95d7405bd33e2cc7f05faca20c405': parameters['command_template']['sha256'],
        '4b2e38361db2780c2da4c392b8dff86e5b20bac31dcfe28354ee85459b8abb46': parameters['terminal_contract']['sha256'],
        'persistent-string-promotion-boundary-selection-v7-draft/boundary-bindings.draft.json': str(BINDING.relative_to(E)),
        'e1a168fdf3ebc5b3cbcef2b9cf6103eeeca3cee4e3ada103fb4262d92fb0f683': parameters['binding']['sha256'],
        'persistent-string-promotion-boundary-selection-v7-draft/history-selection.json': str(Path(parameters['selected_history']['path']).relative_to(E)),
        '5accba5115bb6312887c6cb6abee330909a296904d0561561f63b3c2f24abf8a': parameters['selected_history']['sha256'],
        'persistent-string-promotion-boundary-preparation-acceptance-contract-v7.json': CONTRACT.name,
        'f283b7bcb1758d04bdf91f05b6483842cce416a0492d85058abd04c99a2b4e0c': CONTRACT_SHA,
        7570: parameters['input_count'],
        1638318523: parameters['input_bytes'],
        7571: parameters['input_count'] + 1,
    }
''')
source = replace_definition(source, 'generate_source', r'''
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
    for node in ast.walk(before):
        if isinstance(node, ast.Constant) and type(node.value) in (str, int) and node.value in values:
            hits[node.value] += 1
            changes.append((offsets[node.lineno - 1] + node.col_offset,
                            offsets[node.end_lineno - 1] + node.end_col_offset,
                            repr(values[node.value]), repr(node.value), node.lineno))
    expected_hits = {key: (4 if key in (7570, 1638318523) else 1) for key in values}
    need(hits == expected_hits and sum(hits.values()) == 21, 'closed exact baseline literal census')
    for first, last, replacement, _, _ in sorted(changes, reverse=True):
        raw = raw[:first] + replacement.encode() + raw[last:]
    result = raw.decode()
    after = ast.parse(result)
    class Expected(ast.NodeTransformer):
        def visit_Constant(self, node):
            if type(node.value) in (str, int) and node.value in values:
                node.value = values[node.value]
            return node
    need(ast.dump(Expected().visit(copy.deepcopy(before)), include_attributes=False)
         == ast.dump(after, include_attributes=False), 'only exact literal AST delta')
    def definitions(tree, text):
        return {node.name: (ast.dump(node, include_attributes=False), ast.get_source_segment(text, node))
                for node in tree.body if isinstance(node, ast.FunctionDef)}
    conserved = definitions(before, source)
    need(conserved == definitions(after, result) and len(conserved) == 4, 'all four function bytes and AST unchanged')
    conservation = {
        'schema': 'persistent_string_promotion_capture_v7_acceptance_conservation_v1',
        'unchanged_functions': list(conserved), 'function_bytes_and_AST_unchanged': True,
        'literal_replacements': [{'baseline_literal': label, 'line': line, 'replacement_expression': replacement}
                                 for _, _, replacement, label, line in sorted(changes)],
        'literal_replacement_count': len(changes), 'all_other_AST_unchanged': True,
        'sessions_leader_control_counts_and_acceptance_generation_unchanged': True,
        'actual_capture_or_acceptance_executed': False, 'proof_acceptance': False, 'full_port_complete': False,
    }
    return result, conservation
''')
ast.parse(source)
generator = save('build-acceptance.py', source.encode())

test = read('test-source.py', '87cbfb4b3fb2880bfe0905674e79b6c34576693710d23fabb526770ef5b87a6a').decode()
test = test.replace('persistent-string-promotion-boundary-preparation-source-v6/acceptance', 'persistent-string-promotion-boundary-preparation-source-v7/acceptance')
test = test.replace('persistent_string_promotion_capture_v6_', 'persistent_string_promotion_capture_v7_')
test = test.replace("report['literal_replacement_count'] == 27", "report['literal_replacement_count'] == 21")
test = test.replace("'persistent-string-promotion-boundary-bindings-v5',\n                                  'persistent-string-promotion-boundary-preparation-root-launch-v6',\n                                  'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v5.json'",
                    "'persistent-string-promotion-boundary-preparation-v7',\n                                  'persistent-string-promotion-boundary-preparation-root-launch-v7',\n                                  'persistent-string-promotion-boundary-preparation-source-v6'")
test = test.replace('persistent-string-promotion-boundary-preparation-root-launch-v7/tool-terminal-collection.json', 'persistent-string-promotion-boundary-preparation-root-launch-v8/tool-terminal-collection.json')
test = test.replace('persistent-string-promotion-boundary-preparation-acceptance-contract-v6.json', 'persistent-string-promotion-boundary-preparation-acceptance-contract-v7.json')
test = test.replace("'future_record_path', 'history_path', 'preparation_result_path', 'tool_terminal_collection_path'", "'tool_terminal_collection_path'")
test = test.replace('acceptance contract changes only four fixed path fields', 'acceptance contract changes only collection path')
test = test.replace("assert report['literal_replacement_count'] == 21", "assert report['literal_replacement_count'] == 21\nassert report['sessions_leader_control_counts_and_acceptance_generation_unchanged'] is True")
ast.parse(test)
test_ref = save('test-source.py', test.encode())

parameters = json.loads(read('PARAMETERS.pending.json', '8aa2c28b7c610fbb1a14f866b776bbdce91659cec72ae2c18097b05c479475ec'))
parameters['schema'] = 'persistent_string_promotion_capture_v7_acceptance_parameters_v1'
for key, path in (
    ('binding', E / 'persistent-string-promotion-boundary-selection-v8-draft/boundary-bindings.draft.json'),
    ('selected_history', E / 'persistent-string-promotion-boundary-selection-v8-draft/history-selection.json'),
    ('command_template', H.parent / 'command-template.json'),
    ('terminal_contract', H.parent / 'terminal-collection-contract.json'),
):
    parameters[key] = {'path': str(path), 'sha256': None}
parameters['input_count'] = None
parameters['input_bytes'] = None
parameter_ref = save('PARAMETERS.pending.json', parameters)
result = {'schema': 'persistent_string_promotion_capture_v7_acceptance_scaffold_derivation_v1',
          'generator': generator, 'tests': test_ref, 'pending_parameters': parameter_ref,
          'baseline_candidate': {'path': str(OLD / 'confirm-preparation.candidate.py'), 'sha256': '49131a557faecde4d07b9def6ad59e22cb491c07ccc342f3666bdf4dff6aa47f'},
          'prior_source_packet_modified': False, 'candidate_generated': False, 'candidate_executed': False,
          'actual_capture_or_acceptance_executed': False, 'proof_acceptance': False, 'full_port_complete': False}
save('scaffold-derivation.json', result)
print(json.dumps(result, sort_keys=True))
