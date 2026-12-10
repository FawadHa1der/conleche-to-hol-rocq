"""Fictional exact-callsite regression; no actual proof/history bytes are read.

The predecessor providers are routing fixtures, not accepted history validators.
Only the unchanged V6 legacy_predecessors function and draft adapters run here.
This records an interface finding, not a source clearance or actual boundary audit.
"""
import ast
import hashlib
import json
from pathlib import Path

BASE = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
MATERIALIZER = BASE / 'persistent-string-promotion-boundary-builder-source-v1/materialize_boundary.py'
LEGACY = BASE / 'launch-persistent-string-promotion-actual-v6.py'
LEGACY_SHA = '15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42'
materializer_raw = MATERIALIZER.read_bytes()
legacy_raw = LEGACY.read_bytes()
assert hashlib.sha256(legacy_raw).hexdigest() == LEGACY_SHA
module = {'__name__': '_draft_audit_materializer'}
exec(compile(materializer_raw, str(MATERIALIZER), 'exec'), module)
legacy_tree = ast.parse(legacy_raw)
node = next(n for n in legacy_tree.body if isinstance(n, ast.FunctionDef) and n.name == 'legacy_predecessors')

path = '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/FICTIONAL-interface-only/input.txt'
raw = b'fictional finite bytes; no runtime payload\n'
sha = hashlib.sha256(raw).hexdigest()
policy = {'fictional_policy': True}
plan = {'predecessors': {'native': {'command_inputs_sha256': {path: sha}, 'runner_policy': policy},
                         'promotion694': {}, 'prefix1713': {}}}
receipt = {'inputs': {path: sha}, 'policy': policy, 'leader': {'fixture': True}}
scope = {
    'failed_native': lambda snapshot, gate: ({'fixture': True}, {'finished_utc': 1}, receipt),
    'failed_promotion': lambda snapshot, gate: ({'fixture': True}, {'started_utc': 2, 'finished_utc': 3}, {}, []),
    'failed_prefix': lambda snapshot, gate: ({'fixture': True}, {'started_utc': 4}, {'leader': {'fixture': True}}),
    'timestamp': lambda value: value,
    'same_json': lambda left, right: left == right,
    'require': module['require'],
}
exec(compile(ast.Module(body=[node], type_ignores=[]), '<exact pinned V6 legacy_predecessors>', 'exec'), scope)
memory = module['Memory']({path: sha}, {path: raw})
assert memory.bind(path, sha) == raw
try:
    scope['legacy_predecessors'](memory, plan)
except TypeError as error:
    observed_error = str(error)
    assert "missing 1 required positional argument: 'h'" in observed_error
else:
    raise AssertionError('raw Memory unexpectedly accepted pair-valued snapshot bind')
snapshot = module['RetainedSnapshot'](memory)
result = scope['legacy_predecessors'](snapshot, plan)
assert set(result) == {'native', 'promotion694', 'prefix1713'}
assert all(row['proof_acceptance'] is False for row in result.values())
assert snapshot.read(path, sha) == raw
assert snapshot.file(path, sha) == sha
assert tuple(str(x) for x in snapshot.bind(path)) == (path, path)
assert memory.bind(path, sha) == raw
selected = set('parse_proc_stat validate_leader validate_absence prefix_timestamp failed_prefix require integer timestamp failed_native failed_promotion legacy_predecessors failed_promotion_v2 false_flags leader_union exact_leaders collected_pair preserved_v2 hol_precommand completed_prefix_metadata historical_predecessors descriptor preservation_boundary2664 predecessors verify_recipe'.split())
calls = []
for function in legacy_tree.body:
    if not isinstance(function, ast.FunctionDef) or function.name not in selected:
        continue
    for call in ast.walk(function):
        if isinstance(call, ast.Call) and isinstance(call.func, ast.Attribute) and isinstance(call.func.value, ast.Name) and call.func.value.id == 'snapshot':
            calls.append({'function': function.name, 'line': call.lineno, 'method': call.func.attr,
                          'positional_arguments': len(call.args), 'keyword_arguments': [x.arg for x in call.keywords]})
assert {call['method'] for call in calls} == {'bind', 'file', 'json'}
assert [call for call in calls if call['method'] == 'bind'] == [
    {'function': 'legacy_predecessors', 'line': 339, 'method': 'bind', 'positional_arguments': 1, 'keyword_arguments': []}]
print(json.dumps({
    'schema': 'boundary_builder_draft_snapshot_interface_witness_v1',
    'materializer_source_sha256': hashlib.sha256(materializer_raw).hexdigest(),
    'legacy_source_sha256': LEGACY_SHA,
    'exact_v6_callsite_line': 339,
    'raw_memory_expected_failure': observed_error,
    'lexical_snapshot_exact_callsite_passed': True,
    'legacy_selected_snapshot_call_count': len(calls),
    'legacy_selected_snapshot_methods': sorted({call['method'] for call in calls}),
    'full_predecessor_validation_executed': False,
    'actual_runtime_inputs_read': False,
    'filesystem_canonicalization_observed': False,
    'source_review_clearance': False,
    'proof_acceptance': False,
    'full_port_complete': False,
}, sort_keys=True))
