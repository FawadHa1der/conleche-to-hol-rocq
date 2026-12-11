"""Create inert exclusive issuer V8 source; never import or invoke its flow."""
import ast
import copy
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
E = R / 'verification/cloud/evidence'
H = E / 'persistent-string-promotion-boundary-preparation-source-v7'
OLD = E / 'persistent-string-promotion-boundary-preparation-root-launch-v7/issue-request.py'
O = E / 'persistent-string-promotion-boundary-preparation-root-launch-v8'
BASELINE_SHA = 'a332501ea9ea64e1dd33d7c39cc4da104438b991e005bb07f74ef586b3e09954'
raw = OLD.read_bytes()
assert hashlib.sha256(raw).hexdigest() == BASELINE_SHA
source = raw.decode()
changes = {
    'persistent-string-promotion-boundary-preparation-source-v6': 'persistent-string-promotion-boundary-preparation-source-v7',
    'persistent-string-promotion-boundary-preparation-root-launch-v7': 'persistent-string-promotion-boundary-preparation-root-launch-v8',
    'persistent-string-promotion-boundary-preparation-root-source-review-v6.json': 'persistent-string-promotion-boundary-preparation-root-source-review-v7.json',
    'persistent-string-promotion-boundary-preparation-root-disposition-v7.json': 'persistent-string-promotion-boundary-preparation-root-disposition-v8.json',
    'persistent-string-promotion-boundary-preparation-v7': 'persistent-string-promotion-boundary-preparation-v8',
}
before = ast.parse(source)
offsets = [0]
for line in raw.splitlines(keepends=True):
    offsets.append(offsets[-1] + len(line))
spans = []
for node in ast.walk(before):
    if isinstance(node, ast.Constant) and type(node.value) is str and node.value in changes:
        spans.append((offsets[node.lineno - 1] + node.col_offset,
                      offsets[node.end_lineno - 1] + node.end_col_offset, node.value))
assert len(spans) == 5 and {value for _, _, value in spans} == set(changes)
generated = raw
for first, last, value in sorted(spans, reverse=True):
    generated = generated[:first] + repr(changes[value]).encode() + generated[last:]
after = ast.parse(generated)
class Expected(ast.NodeTransformer):
    def visit_Constant(self, node):
        if type(node.value) is str and node.value in changes:
            node.value = changes[node.value]
        return node
assert ast.dump(Expected().visit(copy.deepcopy(before)), include_attributes=False) == ast.dump(after, include_attributes=False)
def definitions(tree, text):
    return {node.name: (ast.dump(node, include_attributes=False), ast.get_source_segment(text, node))
            for node in tree.body if isinstance(node, ast.FunctionDef)}
old_functions = definitions(before, source)
assert old_functions == definitions(after, generated.decode()) and len(old_functions) == 2
def write(path, data):
    with path.open('xb') as stream:
        stream.write(data)
    return {'path': str(path), 'sha256': hashlib.sha256(data).hexdigest()}
def save(path, value):
    return write(path, (json.dumps(value, indent=2, sort_keys=True) + '\n').encode())
assert not O.exists() and not O.is_symlink(), 'fresh exclusive root launch source directory required'
O.mkdir(exist_ok=False)
issuer = write(O / 'issue-request.py', generated)
conservation = save(H / 'issuer-conservation.json', {
    'schema': 'persistent_string_promotion_capture_v7_issuer_source_conservation_v1',
    'baseline': {'path': str(OLD), 'sha256': BASELINE_SHA}, 'source': issuer,
    'changed_path_literals': changes, 'literal_count': 5, 'unchanged_functions': list(old_functions),
    'all_function_bytes_and_AST_unchanged': True, 'all_other_AST_unchanged': True,
    'resource_and_dispatch_logic_unchanged': True, 'request_issued': False,
    'resource_or_process_observations_performed': False, 'actual_capture_executed': False,
    'proof_acceptance': False, 'full_port_complete': False,
})
result = {
    'schema': 'persistent_string_promotion_capture_v7_issuer_source_generation_v1',
    'source': issuer, 'baseline': {'path': str(OLD), 'sha256': BASELINE_SHA}, 'conservation': conservation,
    'only_inert_source_created': True, 'request_issued': False, 'execution_authorization': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
save(H / 'issuer-generation.json', result)
print(json.dumps(result, sort_keys=True))
