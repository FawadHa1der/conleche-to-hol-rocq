"""Correct combined-authority scope without rerunning or changing source tests."""
import ast
import copy
import hashlib
import json
from pathlib import Path

I = Path(__file__).parent
Q = I.parent
E = Q.parent
C = E.parent
pins = {}
checks = []
def read(path, h):
    with Path(path).open('rb') as stream:
        b = stream.read(16 * 2**20 + 1)
    assert len(b) <= 16 * 2**20 and hashlib.sha256(b).hexdigest() == h
    pins[str(path)] = h
    return b
def yes(label, condition):
    assert condition, label
    checks.append(label)
def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
def emit(name, doc):
    raw = encode(doc)
    with (I / name).open('xb') as stream:
        stream.write(raw)
    ref = {'path': str(I / name), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}
    pins[ref['path']] = ref['sha256']
    return ref

prior = json.loads(read(I / 'review.json', '526b96b13055005da52bc76ea5a3bb9348fc92e70c3b5c9872fd5e07a801caed'))
recipe = json.loads(read(I / 'combined-runtime-union-recipe.json', '41dde8e4316821534940d74ea0591d505efe79e2764384d84d8f6fec80e3d681'))
root_path = C / 'persistent-string-promotion-recovery-root-source-review-v13.json'
peer_path = C / 'persistent-string-promotion-recovery-independent-source-review-v13.json'
root = json.loads(read(root_path, '19a88b4ded215981b4eee45bab3c9187152f3fd0599ea607ccb02b261fd0552c'))
peer = json.loads(read(peer_path, '6ab1a790d8219fcca4ccd64e9f76ee81f61186f8b50266230a8ba7753fe35968'))
mat_path = E / 'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py'
mat = read(mat_path, '5e57cfd017a212e448e2d70c8f790d5b974ad71d410ffb977aa7699554cd3e71')
def assigned(raw, name):
    return next(n.value for n in ast.parse(raw).body if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == name)
sources = ast.literal_eval(assigned(mat, 'SOURCES'))
plan = json.loads(read(*sources['plan']))
helpers = ast.literal_eval(assigned(read(*sources['guard']), 'HELPERS'))
old_component = dict(plan['source_inputs'])
for k in ['plan', 'guard', 'outer', 'source_peer', 'prepared_context', 'prepared_context_root', 'prepared_context_peer']:
    p, h = sources[k]
    assert p not in old_component or old_component[p] == h
    old_component[p] = h
for n, h in helpers.items():
    p = str(C / (n + '.py'))
    assert p not in old_component or old_component[p] == h
    old_component[p] = h
yes('old component900 is subset of old source authority1278', len(old_component) == 900 and len(root['checked_files']) == 1278 and all(root['checked_files'].get(p) == h for p, h in old_component.items()))
yes('old independent source map1276 remains separate authority evidence', len(peer['checked_files']) == 1276 and root['independent_source_review'] == {'path': str(peer_path), 'sha256': pins[str(peer_path)]})
extra = {p: h for p, h in root['checked_files'].items() if p not in old_component}
yes('exactly378 old root source obligations lie outside componentminimum', len(extra) == 378)

placement_path = Q / 'placement-inputs.json'
placement = json.loads(read(placement_path, 'c0932508e89326de7ad2c5c31dbeb53abb3e56a2142e30082de3f8b9580e6961'))
source = read(Q / 'build.draft01.py', prior['builder']['sha256'])
constants = {}
for name in ['C', 'E', 'G', 'FIXED', 'TARGETS']:
    constants[name] = eval(compile(ast.Expression(assigned(source, name)), '<isolated-builder-constant>', 'eval'), {'__builtins__': {}}, constants)
fixed = constants['FIXED']
expected = {}
for ref in fixed.values():
    b = read(ref['path'], ref['sha256'])
    expected[ref['path']] = {'sha256': ref['sha256'], 'bytes': len(b)}
yes('placement metadata API exact nine authenticated offline input buffers', placement['input_metadata'] == expected and placement['input_count'] == 9 and placement['input_bytes'] == sum(row['bytes'] for row in expected.values()) == 991739)
yes('placement API names exact selected builder and held-buffer semantics', placement['api'] == 'build(metadata_buffers)' and placement['metadata_buffers_are_exact_path_to_bytes_map'] is True and placement['returned_files_use_proposed_target_keys_but_are_held_bytes_only'] is True and placement['selected_builder'] == {k: prior['builder'][k] for k in ['path', 'sha256']})
for role, ref in prior['held_files'].items():
    yes('placement metadata exact reviewed held output ' + role, placement['held_outputs'][role] == {**ref, 'proposed_target_path': constants['TARGETS'][role]})
yes('placement metadata asserts no current canonical or combined clearance', all(placement[k] is None for k in ['actual_target_placement_record', 'canonical_source_clearance', 'combined_source_map_clearance']) and all(placement[k] is False for k in ['execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete']))

qualified = copy.deepcopy(recipe)
qualified['schema'] = 'promotion_v13_g7_893_route_combined_runtime_component_recipe_v2'
qualified['status'] = 'component_only_pending_full_combined_source_authority_audit'
qualified['supersedes_overbroad_recipe'] = {'path': str(I / 'combined-runtime-union-recipe.json'), 'sha256': pins[str(I / 'combined-runtime-union-recipe.json')], 'reason': 'The initial901 union was incorrectly described as a complete combined-root authority map. It is only the MAT/guard direct component.'}
qualified['expected_component_distinct_count'] = qualified.pop('expected_complete_distinct_count')
qualified['component_resolved_content_pin_predictions'] = qualified.pop('resolved_content_pin_predictions')
qualified['component_resolved_content_pin_count'] = qualified.pop('resolved_content_pin_count')
qualified['complete_combined_runtime_count'] = None
qualified['complete_combined_runtime_map'] = None
qualified['full_combined_source_authority_reviewed'] = False
qualified['old_authority_scope_pending'] = {
    'old_root': {'path': str(root_path), 'sha256': pins[str(root_path)], 'checked_count': 1278},
    'old_peer': {'path': str(peer_path), 'sha256': pins[str(peer_path)], 'checked_count': 1276},
    'old_component_count': 900, 'old_root_outside_component_count': 378,
    'old_root_outside_component_declared_pins': dict(sorted(extra.items())),
    'status': 'separate audit must account for original/current Rocq source and historical recipe authority before any final combined-map issue; no payload leaves read here',
}
qualified['completion_rules'] = [
    'Use this recipe only for the MAT/guard direct component, never as the final combined runtime checked_files map.',
    'Authenticate actual immutable current peer bytes at its typed pending path before filling its null digest; verify all four operational placements against held predictions.',
    'The isolated component is exactly900 predicted entries plus the observed peer entry,901 total, with equal digests for every duplicate. Keep the five new offline repair leaves and current-root self hash outside this component.',
    'Before issuing full combined source authority, independently account for all1278 old root entries and1276 old peer entries, including378 old root obligations outside the component and the current694/original583/recipe obligations. Explicitly justify any retargeting or exclusion.',
    'Merge the reviewed historical/source-authority obligations with the component only after that audit; preserve direct reader requirements and reject conflicting duplicates.',
    'The full final count/map is unresolved here. Do not enforce901 as the full root map or silently drop old authority solely because it is not in the component.',
    'Keep five new repair provenance leaves offline unless a separately identified direct reader requires one; do not recursively copy offline checked maps into runtime source authority.',
    'Preserve all physical selection and other historical/base/recipe/archive/binding/history requirements independently; this component is not total capture selection.',
]
component_ref = emit('combined-runtime-component-recipe-v2.json', qualified)
with Path(__file__).open('rb') as stream:
    b = stream.read(16 * 2**20 + 1)
assert len(b) <= 16 * 2**20
pins[str(Path(__file__))] = hashlib.sha256(b).hexdigest()
final = copy.deepcopy(prior)
final['schema'] = 'promotion_v13_g7_893_route_independent_source_review_v2'
final['supersedes_initial_review_scope'] = {'path': str(I / 'review.json'), 'sha256': pins[str(I / 'review.json')], 'reason': 'Source/API/held-byte checks remain valid; final combined-map sufficiency was not established. The component-only recipe corrects that overclaim additively.'}
final['combined_runtime_union_recipe'] = component_ref
final['combined_runtime_map_obligation'] = {
    'component_only': True, 'component_count': 901, 'guard_component_count': 898,
    'component_pending_peer_hash': None, 'component_recipe': component_ref,
    'full_combined_runtime_count': None, 'full_combined_runtime_map': None,
    'full_combined_source_authority_reviewed': False,
    'old_root_count': 1278, 'old_peer_count': 1276, 'old_root_extra_obligations_outside_component': 378,
    'pending_separate_audit': 'current694/original583/historical-recipe and every old-root/peer source obligation; physical selection preservation alone does not establish new source clearance',
    'no_final_combined_clearance_or_runtime_authority': True,
}
final['additional_scope_and_api_checks'] = checks
final['additional_scope_and_api_check_count'] = len(checks)
final['source_API_review_passed'] = True
final['combined_source_sufficiency_passed'] = False
final['pending_combined_authority_findings'] = ['The901 direct component omits378 old root authority entries. A separate audit must resolve these before final combined source review.']
final['placement_input_metadata'] = {'path': str(placement_path), 'sha256': pins[str(placement_path)]}
final['checked_files'].update(pins)
final_ref = emit('review-v2.json', final)
print(json.dumps({'final_review': final_ref, 'qualified_component_recipe': component_ref, 'additional_checks': len(checks), 'source_API_review_passed': True, 'combined_source_sufficiency_passed': False, 'full_port_complete': False}, sort_keys=True))
