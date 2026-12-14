"""Metadata-only delta test for the893-input successor; never execute outputs."""
import ast
import builtins
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess

E = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
OLD = E / 'persistent-string-promotion-v13-g7-coherent-route-source-v1'
OUT = E / 'persistent-string-promotion-v13-g7-coherent-route-source-v2'
OLD_SHA = '2c29b08ee103b155864c291d13fa9e70602363e50b714e6bbe248c315ae74397'
NEW_SHA = '0a0a685ddc4fb03bfeb919e05afa5e5df6a548bbbe472aa969fc014527c8b372'
checks, negatives, checked = [], [], {}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def check(value, label):
    if not value:
        raise AssertionError(label)
    checks.append(label)

def read(path, expected):
    with path.open('rb') as stream:
        raw = stream.read(16 * 2**20 + 1)
    check(len(raw) <= 16 * 2**20 and sha(raw) == expected, 'bounded authenticated ' + str(path))
    checked[str(path)] = {'sha256': expected, 'bytes': len(raw)}
    return raw

def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()

before = read(OLD / 'build.draft02.py', OLD_SHA)
source = read(OUT / 'build.draft01.py', NEW_SHA)
prior_manifest = json.loads(read(OLD / 'source-manifest.json', '5803c15bc18526f99442b7ba54871f6a96534feb63eb7dd5f0381eb5698754ae'))
read(OLD / 'freeze.json', '317d78ed04179a7741de89efe35176c666152108c94ec13b9283049fd996879a')
prior = json.loads(read(OLD / 'regression.json', '83c917b512d48f1da29cc6faefb9d8430c036077a617b03b95668b7e78739fa5'))
changes = [
    (b"    for name in CONTEXT_HELPER_KEYS + ('held_helper_root',):\n        ref = FIXED[name]\n        need(ref['path'] not in added, 'distinct new explicit helper/control paths')\n        added[ref['path']] = ref['sha256']\n    need(len(added) == 6 and not (set(added) & set(old_inputs)), 'six fresh additive source obligations')",
     b"    need(len(added) == 1 and not (set(added) & set(old_inputs)), 'one fresh operational helper obligation')"),
    (b"len(result['source_inputs']) == 898", b"len(result['source_inputs']) == 893"),
    (b"'old_source_input_count': 892, 'new_source_input_count': 898, 'added_explicit_source_pins': added,",
     b"'old_source_input_count': 892, 'new_source_input_count': 893, 'added_explicit_source_pins': added,\n        'offline_helper_clearance_provenance': {name: dict(FIXED[name]) for name in CONTEXT_HELPER_KEYS + ('held_helper_root',)},"),
]
expected_source = before
for old, new in changes:
    check(expected_source.count(old) == 1, 'unique exact source delta')
    expected_source = expected_source.replace(old, new)
check(expected_source == source, 'selected source has only three enumerated transformations')
old_tree, new_tree = ast.parse(before), ast.parse(source)
for old, new in zip(old_tree.body, new_tree.body):
    if isinstance(old, ast.FunctionDef) and old.name in ('_plan', 'build'):
        continue
    check(ast.get_source_segment(before.decode(), old) == ast.get_source_segment(source.decode(), new), 'unchanged builder definition/assignment ' + (getattr(old, 'name', None) or str(old.lineno)))
check(len(old_tree.body) == len(new_tree.body), 'no extra source statements')
module = {'__name__': '_pure_893_route_builder', '__file__': str(OUT / 'build.draft01.py')}
exec(compile(source, '<pure893sourcebuilder>', 'exec'), module)
fixed, targets = module['FIXED'], module['TARGETS']
buffers = {ref['path']: read(Path(ref['path']), ref['sha256']) for ref in fixed.values()}
old_held = {role: read(Path(ref['path']), ref['sha256']) for role, ref in prior['held_outputs'].items()}
guard_path = OLD / 'test-and-hold.py'
guard_source = read(guard_path, prior_manifest['checked_files'][str(guard_path)])
nodes = [node for node in ast.parse(guard_source).body if isinstance(node, ast.ClassDef) and node.name == 'Guarded']
check(len(nodes) == 1, 'select only old fixture filesystem/process guard')
guard_scope = dict(builtins=builtins, os=os, Path=Path, subprocess=subprocess)
exec(compile(ast.Module(body=nodes, type_ignores=[]), '<fixtureguardonly>', 'exec'), guard_scope)
original_fixed = copy.deepcopy(fixed)
with guard_scope['Guarded']():
    result = module['build'](buffers)
    expected = copy.deepcopy(result)
    result['report']['held_candidate_root']['sha256'] = '0' * 64
    result['report']['offline_helper_clearance_provenance']['held_helper_root']['path'] = '/tmp/fictional'
    result['report']['offline_helper_clearance_provenance']['helper']['sha256'] = '1' * 64
    result['files'].clear()
    check(fixed == original_fixed, 'new offline-provenance report has no mutable authority aliases')
    result = module['build'](buffers)
    check(result == expected, 'deterministic outputs survive public result mutation')
files, report = result['files'], result['report']
old_plan = json.loads(old_held['plan'])
plan = json.loads(files[targets['plan']])
offline = {fixed[name]['path']: fixed[name]['sha256'] for name in module['CONTEXT_HELPER_KEYS'] + ('held_helper_root',)}
check(len(offline) == 5, 'five explicit offline provenance descriptors')
expected_plan = copy.deepcopy(old_plan)
for path, digest in offline.items():
    check(expected_plan['source_inputs'].pop(path) == digest, 'only chosen new898 runtime provenance leaf removed ' + path)
check(encode(expected_plan) == files[targets['plan']], 'independent inverse-plan serialization equals selected893 bytes')
check(len(plan['source_inputs']) == 893 and not set(offline) & set(plan['source_inputs']), 'no five offline repair leaves reintroduced in source_inputs')
baseline_plan = json.loads(buffers[fixed['old_plan']['path']])
check(len(baseline_plan['source_inputs']) == 892 and all(plan['source_inputs'].get(path) == digest for path, digest in baseline_plan['source_inputs'].items()), 'all original892 obligations retained')
additions = {path: digest for path, digest in plan['source_inputs'].items() if path not in baseline_plan['source_inputs']}
check(additions == {targets['helper']: fixed['helper']['sha256']} == report['added_explicit_source_pins'], 'one fresh operational helper is the sole new runtime source input')
check(plan['historical_representation'] == old_plan['historical_representation'], 'all context, policy, limits and representation fields unchanged from898')
check(all(plan[key] == old_plan[key] for key in plan if key != 'source_inputs'), 'every other plan field preserved exactly')
check(files[targets['helper']] == old_held['helper'], 'held helper exactce4 unchanged')
old_plan_sha, new_plan_sha = sha(old_held['plan']), sha(files[targets['plan']])
old_outer_sha, new_outer_sha = sha(old_held['outer']), sha(files[targets['outer']])
check(old_held['outer'].count(old_plan_sha.encode()) == 1 and old_held['outer'].replace(old_plan_sha.encode(), new_plan_sha.encode()) == files[targets['outer']], 'outer delta only exact plan hash literal')
guard_expected = old_held['guard']
check(guard_expected.count(old_plan_sha.encode()) == 1 and guard_expected.count(old_outer_sha.encode()) == 1, 'unique dependent guard hash literals')
guard_expected = guard_expected.replace(old_plan_sha.encode(), new_plan_sha.encode()).replace(old_outer_sha.encode(), new_outer_sha.encode())
check(guard_expected == files[targets['guard']], 'guard delta only exact plan and outer hash literals')
for role in ('outer', 'guard'):
    old_text, new_text = old_held[role].decode(), files[targets[role]].decode()
    old_defs = [node for node in ast.parse(old_text).body if isinstance(node, (ast.FunctionDef, ast.ClassDef))]
    new_defs = [node for node in ast.parse(new_text).body if isinstance(node, (ast.FunctionDef, ast.ClassDef))]
    check(len(old_defs) == len(new_defs) and all(ast.get_source_segment(old_text, a) == ast.get_source_segment(new_text, b) for a, b in zip(old_defs, new_defs)), 'all emitted ' + role + ' functions/classes byte-exact')
check(report['actual_target_placement_record'] is None and report['canonical_helper_source_clearance'] is None and report['future_combined_root']['sha256'] is None and report['future_combined_peer']['sha256'] is None, 'actual and combined authority remain pending')
check(report['old_source_input_count'] == 892 and report['new_source_input_count'] == 893, 'correct component counts without future total-selection forecast')

def reject(name, fn):
    try:
        with guard_scope['Guarded']():
            fn()
    except (ValueError, KeyError) as exc:
        negatives.append({'case': name, 'exception': type(exc).__name__, 'message': str(exc)[:200]})
    else:
        raise AssertionError('negative passed ' + name)

for name, ref in fixed.items():
    missing = dict(buffers); missing.pop(ref['path'])
    reject('missing offline metadata ' + name, lambda value=missing: module['build'](value))
    wrong = dict(buffers); wrong[ref['path']] = wrong[ref['path']] + b' '
    reject('wrong authenticated offline hash ' + name, lambda value=wrong: module['build'](value))
extra = dict(buffers); extra['/tmp/unselected-input'] = b''
reject('foreign supplied leaf', lambda: module['build'](extra))
for forbidden in (targets['plan'], targets['outer'], targets['guard'], module['FUTURE_COMBINED_ROOT'], module['FUTURE_COMBINED_PEER']):
    mutated = copy.deepcopy(baseline_plan)
    mutated['source_inputs'].pop(next(iter(mutated['source_inputs'])))
    mutated['source_inputs'][forbidden] = '0' * 64
    reject('same-count injected output/review cycle ' + forbidden, lambda value=mutated: module['_plan'](value, {'path': targets['helper'], 'sha256': fixed['helper']['sha256']}))
for flag in ('ready', 'execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'):
    mutated = copy.deepcopy(baseline_plan); mutated[flag] = True
    reject('authority flag ' + flag, lambda value=mutated: module['_plan'](value, {'path': targets['helper'], 'sha256': fixed['helper']['sha256']}))
check(len(negatives) == 29, '29 targeted authentication/cycle/authority rejections')
held = OUT / 'held'; held.mkdir()
descriptors = {}
for role, target in targets.items():
    filename = {'helper': 'recovery_operational_v14.py', 'plan': 'plan-v14.json', 'outer': 'outer-v14.py', 'guard': 'guard-v14.py'}[role]
    path = held / filename
    with path.open('xb') as stream:
        stream.write(files[target])
    descriptors[role] = {'path': str(path), 'sha256': sha(files[target]), 'bytes': len(files[target]), 'proposed_target_path': target}
total = sum(row['bytes'] for row in descriptors.values())
output = {
    'schema': 'promotion_v13_g7_893_held_route_author_regression_v1',
    'selected_builder': {'path': str(OUT / 'build.draft01.py'), 'sha256': NEW_SHA},
    'immutable_898_predecessor_manifest': {'path': str(OLD / 'source-manifest.json'), 'sha256': '5803c15bc18526f99442b7ba54871f6a96534feb63eb7dd5f0381eb5698754ae'},
    'check_count': len(checks), 'checks': checks, 'rejection_count': len(negatives), 'rejections': negatives,
    'checked_source_and_metadata': checked, 'held_outputs': descriptors, 'held_source_bytes': total,
    'derivation': report, 'removed_new_provenance_inputs_only': offline,
    'original892_runtime_obligations_removed': False,
    'subsequent_combined_maps_must_equal_actual_required_reader_union': True,
    'offline_provenance_must_not_be_implicitly_expanded_into_runtime_map': True,
    'future_total_selection_count': None, 'future_total_selection_bytes': None,
    'no_final_memory_or_capture_feasibility_claim': True,
    'generated_source_executed': False, 'actual_target_writes': False,
    'execution_authorization': False, 'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False,
}
data = encode(output)
with (OUT / 'regression.json').open('xb') as stream:
    stream.write(data)
print(json.dumps({'checks': len(checks), 'rejections': len(negatives), 'held_outputs': descriptors, 'held_source_bytes': total, 'regression_sha256': sha(data), 'full_port_complete': False}, sort_keys=True))
