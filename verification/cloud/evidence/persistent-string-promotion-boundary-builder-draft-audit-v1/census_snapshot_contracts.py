"""Static source-only call/return census; does not execute any proof validator.

Only the explicitly named source files below are opened. Original runtime paths
mentioned in those sources are labels, and are never dereferenced here.
"""
import ast
import hashlib
import json
from pathlib import Path

ROOT = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = ROOT / 'evidence'
OUT = E / 'persistent-string-promotion-boundary-builder-draft-audit-v1'
paths = {
 'materializer': E / 'persistent-string-promotion-boundary-builder-source-v1/materialize_boundary.py',
 'legacy': E / 'launch-persistent-string-promotion-actual-v6.py',
 'recovery': E / 'persistent-string-promotion-recovery-gate-source-v8/recovery_operational_v8.py',
 'post': E / 'hol-remaining100-completed-audit-post-source-v2/validate-retained-terminal.py',
 'audit_guard': E / 'guard-hol-remaining100-completed-audit-v3.py',
 'resource': ROOT / 'hol_remaining100_evidence_v3.py',
 'original_snapshot': ROOT / 'hol_remaining100_snapshot_v2.py',
 'v8_guard': E / 'run-persistent-string-promotion-guard-v8.py',
}
raw = {key: path.read_bytes() for key, path in paths.items()}
expected = {'legacy': '15c8c5b4d9881ca6c3dbc00edd88b71ef993608a48a97ad8e7101fb19a6afc42',
 'recovery': 'bf174f0efc624744185db32f75a1abc375f6d8d6386eec45a5123e1ed75a4204',
 'post': '35d7fcf77065485df9bb0fdafe6b265b5a1253331096b0da6e79168e147227c3',
 'audit_guard': '78662532b88691c4624dbd4f79e421cf3078fb819d2d102100dd5e5a4738d902',
 'resource': 'b114c248e6b30c1b3f8c266684eee692cc1cc1e3e5493b8762dc1308329bd18a',
 'original_snapshot': '33f8e49a9fa0b7e3e96d9e05004236a213bf418c6bcf3a8879bc64ec384a35aa',
 'v8_guard': '616c17459a62591ea81744115d01c20561ad0ea1bc41264abf94a2236fd20c6b'}
for key, sha in expected.items():
    assert hashlib.sha256(raw[key]).hexdigest() == sha, key
trees = {key: ast.parse(value) for key, value in raw.items()}
legacy_names = set('parse_proc_stat validate_leader validate_absence prefix_timestamp failed_prefix require integer timestamp failed_native failed_promotion legacy_predecessors failed_promotion_v2 false_flags leader_union exact_leaders collected_pair preserved_v2 hol_precommand completed_prefix_metadata historical_predecessors descriptor preservation_boundary2664 predecessors verify_recipe'.split())
guard_names = {'require', 'integer', 'timestamp', 'missing_collection_timestamp', 'false_flags', 'leader',
 'identity_key', 'parse_observation', 'exact', 'validate_absence', 'validate_missing_collection',
 'validate_peer', 'verify_receipt', 'verify_later_jobs', 'validate_recovery'}
resource_names = {'natural', 'finite_seconds', 'memory_headroom', 'process_identity', 'verify_resource_evidence'}

def selected(key, names):
    return [node for node in trees[key].body if isinstance(node, (ast.FunctionDef, ast.ClassDef)) and node.name in names]

def calls(nodes, receivers):
    rows = []
    for outer in nodes:
        for node in ast.walk(outer):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and ast.unparse(node.func.value) in receivers:
                rows.append({'enclosing_top_level': outer.name, 'line': node.lineno,
                             'receiver': ast.unparse(node.func.value), 'method': node.func.attr,
                             'positional_arguments': len(node.args), 'keywords': [x.arg for x in node.keywords]})
    return sorted(rows, key=lambda row: row['line'])

census = {
 'selected_v6_predecessors_and_recipe': calls(selected('legacy', legacy_names), {'snapshot'}),
 'v8_recovery_direct_adapter_reads': calls(selected('recovery', {'Inputs'}), {'self.snapshot', 'self.bound'}),
 'v8_recovery_inputs_calls': calls([node for node in trees['recovery'].body if isinstance(node, ast.FunctionDef)], {'inputs'}),
 'post_local_retained_calls': calls(selected('post', {'validate'}), {'self', 'snapshot'}),
 'post_retained_guard_wrapper_calls': calls(selected('post', {'guard_functions', 'retained_guard_context', 'TrackedSnapshot'}), {'snapshot', 'self.retained'}),
 'post_extracted_audit_guard_calls': calls(selected('audit_guard', guard_names), {'snapshot'}),
 'post_extracted_resource_calls': calls(selected('resource', resource_names), {'snapshot'}),
 'v8_source_closure_bound_calls': calls(selected('v8_guard', {'v7_bind_base_source_closure'}), {'bound'}),
}
assert {row['method'] for row in census['selected_v6_predecessors_and_recipe']} == {'bind', 'file', 'json'}
assert {row['method'] for row in census['v8_recovery_direct_adapter_reads']} == {'bind', 'read'}
assert {row['method'] for row in census['post_extracted_resource_calls']} == {'json', 'lines'}
assert {row['method'] for row in census['post_extracted_audit_guard_calls']} == {'file', 'json'}
assert not any(row['method'] in {'tree', 'inventory', 'open_regular', 'finish'} for rows in census.values() for row in rows)

def signatures(key, name):
    cls = next(node for node in trees[key].body if isinstance(node, ast.ClassDef) and node.name == name)
    return {node.name: ast.unparse(node.args) for node in cls.body if isinstance(node, ast.FunctionDef)}

contracts = [
 {'surface': 'RetainedSnapshot.bind(p)', 'return': 'pair of PurePosixPath lexical labels (p,p)',
  'consumer': 'Selected V6 legacy_predecessors unpacks second label and converts it to str.',
  'difference': 'Original Snapshot.bind observes physical ancestors and resolved identity. The finite adapter authenticates a listed supplied leaf and makes no physical observation; actual V8 guard/outer must perform physical checks.'},
 {'surface': 'RetainedSnapshot.read(p, expected=None, retain=True)', 'return': 'exact authenticated bytes when retain is true; SHA256 string when false',
  'consumer': 'V8 recovery Inputs.raw calls read(p,h) and compares bytes with bound.bind(p,h). No selected inherited call uses retain=False; separate true-buffer API tests cover that inherited return contract.'},
 {'surface': 'RetainedSnapshot.file(p, expected=None)', 'return': 'authenticated SHA256 string',
  'consumer': 'V6 selected functions call for authentication; post TrackedSnapshot requires a digest from its own retained adapter, not this outer adapter.'},
 {'surface': 'RetainedSnapshot.json(p, expected=None)', 'return': 'strict duplicate/nonfinite-rejecting decoded JSON value',
  'consumer': 'V6 selected recipe/predecessor functions. Later recovery/guard callbacks use V8 Inputs.json or post-local Retained.json.'},
 {'surface': 'RetainedSnapshot.lines(p)', 'return': 'UTF-8 strings split only at binary LF, retaining LF and final partial line',
  'consumer': 'No selected V6 direct caller; API tests check inherited behavior. Post resource predicates use their own local Retained.lines over captured bytes.'},
 {'surface': 'RetainedSnapshot.files', 'return': 'shared Memory.files path-to-digest map',
  'consumer': 'No selected V6 or direct V8 Inputs caller reads this property. Post TrackedSnapshot has its own fresh .files map, keeping its guard observation census separate.'},
 {'surface': 'Memory.bind(p,h,retain=True,gate=False)', 'return': 'authenticated bytes when retain is true, None when false',
  'consumer': 'V8 Inputs.raw requires bytes; v7_bind_base_source_closure uses retain=False only for its authentication side effect.'},
 {'surface': 'V8 Inputs raw/doc/file/json/lines/pins', 'return': 'typed byte/document/digest/line/map interfaces in the unchanged pinned helper',
  'consumer': 'Recovery bundle, later history, final boundary and extracted guard replay receive Inputs. prepare.later_history instead receives Memory, which provides the same called raw/doc/json surface.'},
]
report = {'schema': 'boundary_builder_draft_nested_snapshot_contract_census_v1',
 'source_files': {str(paths[key]): hashlib.sha256(raw[key]).hexdigest() for key in paths},
 'selected_v6_functions': sorted(legacy_names), 'selected_post_guard_functions': sorted(guard_names),
 'selected_post_resource_functions': sorted(resource_names), 'calls': census,
 'original_snapshot_signatures': signatures('original_snapshot', 'Snapshot'),
 'retained_snapshot_signatures': signatures('materializer', 'RetainedSnapshot'),
 'memory_signatures': signatures('materializer', 'Memory'), 'contracts': contracts,
 'required_extra_snapshot_properties_in_selected_route': [],
 'physical_snapshot_methods_not_reproduced': ['open_regular', 'inventory', 'tree', 'finish', 'paths', 'trees', 'closed'],
 'limitation': 'Static source call census plus separately retained fictional adapter tests; no complete historical chain or actual boundary was executed. Names not selected by the reviewed pure extraction are intentionally excluded.',
 'actual_runtime_inputs_read': False, 'full_chain_validation_executed': False,
 'source_review_clearance': False, 'proof_acceptance': False, 'full_port_complete': False}
target = OUT / 'nested-snapshot-contract-census-v1.json'
target.write_text(json.dumps(report, indent=2, sort_keys=True) + '\n')
print(json.dumps({'report': str(target), 'sha256': hashlib.sha256(target.read_bytes()).hexdigest(),
                  'materializer_sha256': report['source_files'][str(paths['materializer'])],
                  'call_counts': {key: len(rows) for key, rows in census.items()},
                  'source_only': True, 'proof_acceptance': False, 'full_port_complete': False}, sort_keys=True))
