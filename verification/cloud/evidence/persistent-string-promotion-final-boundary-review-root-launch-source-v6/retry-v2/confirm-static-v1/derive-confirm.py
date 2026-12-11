"""Generate only the static confirmation source, with no actual helper call."""
import ast
import copy
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
H = E / 'persistent-string-promotion-final-boundary-review-root-launch-source-v6/retry-v2/confirm-static-v1'
O = E / 'persistent-string-promotion-final-boundary-review-root-launch-v6'
D = E / 'persistent-string-promotion-final-boundary-review-source-v4'
BASELINE = E / 'persistent-string-promotion-final-boundary-review-root-launch-v5/confirm-boundary.py'
BASELINE_SHA = '6914faa93bdc16ea38e598051be537a58c6663f4bbde9b5531ac7c70aeee10ec'
FULL_GENERATOR = H.parent / 'build-companions.py'
FULL_GENERATOR_SHA = '19744edc2a39e4ef689f37ff5c845bdf44484770afc6d68c148900eb3baeafb5'
DRIVER_SHA = '60f531b28c5cc289828336c6e6ddda33f8d013b20803733918b4468a17779209'
COMMAND_SHA = '3f98f44a22340dda3c3ba0eb4fb4b78561a8313939509e9bca1b95b595920589'
TERMINAL_SHA = '89adcd7cfa22a17cfa11f446f4d1f7a11306f084b3e04a5d3de80d3eb4c7398c'
CHANGES = {
    'persistent-string-promotion-final-boundary-review-source-v3': 'persistent-string-promotion-final-boundary-review-source-v4',
    'persistent-string-promotion-final-boundary-review-root-launch-v5': 'persistent-string-promotion-final-boundary-review-root-launch-v6',
    'persistent-string-promotion-final-boundary-review-root-capsule-v5.json': 'persistent-string-promotion-final-boundary-review-root-capsule-v6.json',
    'persistent-string-promotion-final-boundary-review-v5': 'persistent-string-promotion-final-boundary-review-v6',
    'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v5.json': 'persistent-string-promotion-final-boundary-review-root-actual-acceptance-v6.json',
    'f49d25be030981982a98265c47107474c3cf8e6001ebb02a122486aea3938f31': COMMAND_SHA,
    '0e9e9f549f669518378c22a8852c9abe5bdf4e5d034221c0bcd37b9330f09be0': TERMINAL_SHA,
}


def need(value, message):
    if not value:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def validate_static(command, terminal):
    need(command['schema'] == 'persistent_string_promotion_final_boundary_review_command_template_v2', 'command schema')
    need(len(command['argv']) == 9 and command['argv'][5] == str(D / 'review.py')
         and command['argv'][6] == command['argv'][7] == DRIVER_SHA and command['argv'][8] is None,
         'exact inert driver source handoff')
    need(command['capsule_path'] == str(C / 'persistent-string-promotion-final-boundary-review-root-capsule-v6.json'), 'exact capsule path')
    for key in ('actual_command_request', 'actual_root_capsule', 'actual_tool_terminal_collection'):
        need(command[key] is None, 'source template unissued')
    need(terminal['schema'] == 'persistent_string_promotion_final_boundary_review_terminal_contract_v2', 'terminal schema')
    need(terminal['collection_path'] == str(O / 'tool-terminal-collection.json')
         and terminal['outcome_path'] == str(E / 'persistent-string-promotion-final-boundary-review-v6/outcome.json'), 'fixed terminal generation')
    need(terminal['poll_fields'] == ['tool', 'arguments', 'tool_result', 'recorded_utc'], 'strict timed poll wrappers')
    need(terminal['unchanged_post_validator']['sha256'] == '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3', 'unchanged strict validator')
    for value in (command, terminal):
        for key in ('execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'):
            need(value[key] is False, 'inert static contract authority')


def generate(source):
    need(digest(source.encode()) == BASELINE_SHA, 'exact frozen confirmation baseline')
    before = ast.parse(source)
    raw = source.encode()
    offsets = [0]
    for line in raw.splitlines(keepends=True):
        offsets.append(offsets[-1] + len(line))
    spans = []
    for node in ast.walk(before):
        if isinstance(node, ast.Constant) and type(node.value) is str and node.value in CHANGES:
            spans.append((offsets[node.lineno - 1] + node.col_offset,
                          offsets[node.end_lineno - 1] + node.end_col_offset, node.value))
    need(len(spans) == 7 and {value for _, _, value in spans} == set(CHANGES), 'exact seven literal occurrences')
    for first, last, value in sorted(spans, reverse=True):
        raw = raw[:first] + repr(CHANGES[value]).encode() + raw[last:]
    result = raw.decode()
    after = ast.parse(result)
    class Expected(ast.NodeTransformer):
        def visit_Constant(self, node):
            if type(node.value) is str and node.value in CHANGES:
                node.value = CHANGES[node.value]
            return node
    need(ast.dump(Expected().visit(copy.deepcopy(before)), include_attributes=False)
         == ast.dump(after, include_attributes=False), 'only exact closed literal AST delta')
    def functions(tree, text):
        return {node.name: (ast.dump(node, include_attributes=False), ast.get_source_segment(text, node))
                for node in tree.body if isinstance(node, ast.FunctionDef)}
    conserved = functions(before, source)
    need(conserved == functions(after, result) and len(conserved) == 5, 'all five function bytes and AST conserved')
    return result, {'literal_changes': CHANGES, 'literal_count': 7, 'unchanged_functions': list(conserved),
                    'all_function_bytes_and_AST_unchanged': True, 'all_other_AST_unchanged': True}


def main():
    reads = {}
    def read(path, expected):
        raw = path.read_bytes()
        need(digest(raw) == expected, 'exact source or static contract hash')
        reads[str(path)] = expected
        return raw
    baseline = read(BASELINE, BASELINE_SHA).decode()
    full_generator_raw = read(FULL_GENERATOR, FULL_GENERATOR_SHA)
    ast.parse(full_generator_raw)
    command = json.loads(read(D / 'command-template.json', COMMAND_SHA))
    terminal = json.loads(read(D / 'terminal-collection-contract.json', TERMINAL_SHA))
    validate_static(command, terminal)
    generated, conservation = generate(baseline)
    # This scope deliberately has no placeholders for unrelated issue inputs.
    need(not O.exists() and not O.is_symlink(), 'fresh exclusive boundary launch source directory')
    O.mkdir(exist_ok=False)
    def save(path, raw):
        if type(raw) is not bytes:
            raw = (json.dumps(raw, indent=2, sort_keys=True) + '\n').encode()
        with path.open('xb') as stream:
            stream.write(raw)
        return {'path': str(path), 'sha256': digest(raw)}
    target = save(O / 'confirm-boundary.py', generated.encode())
    conservation.update(schema='persistent_string_promotion_boundary_confirm_v6_static_conservation_v1',
                        baseline={'path': str(BASELINE), 'sha256': BASELINE_SHA}, source=target,
                        confirmation_executed=False, proof_acceptance=False, full_port_complete=False)
    conserved = save(H / 'conservation.json', conservation)
    result = {'schema': 'persistent_string_promotion_boundary_confirm_v6_static_source_generation_v1',
              'source': target, 'conservation': conserved, 'checked_source_and_static_metadata': reads,
              'actual_runtime_artifacts_read': False, 'capsule_issued': False, 'confirmation_executed': False,
              'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
    save(H / 'source-generation.json', result)
    print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
