"""Finite independent 893-plan source review; no operational source execution."""
import ast
import copy
import hashlib
import json
import math
import re
import sys
from pathlib import Path

I = Path(__file__).parent
Q = I.parent
E = Q.parent
C = E.parent
OLD = E / 'persistent-string-promotion-v13-g7-coherent-route-source-v1'
checked = {}
checks = []
negative_counts = {}

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def read(path, expected):
    with Path(path).open('rb') as stream:
        raw = stream.read(16 * 2**20 + 1)
    assert len(raw) <= 16 * 2**20 and sha(raw) == expected, str(path)
    checked[str(path)] = expected
    return raw

def yes(label, value):
    assert value, label
    checks.append(label)

def no(category, call):
    try:
        call()
    except (ValueError, KeyError, TypeError, AssertionError):
        negative_counts[category] = negative_counts.get(category, 0) + 1
    else:
        raise AssertionError('accepted invalid case: ' + category)

def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()

old_source = read(OLD / 'build.draft02.py', '2c29b08ee103b155864c291d13fa9e70602363e50b714e6bbe248c315ae74397')
new_source_sha = '0a0a685ddc4fb03bfeb919e05afa5e5df6a548bbbe472aa969fc014527c8b372'
new_source = read(Q / 'build.draft01.py', new_source_sha)
yes('selected successor exactly 16707 bytes', len(new_source) == 16707)
old_review = json.loads(read(OLD / 'independent-v1/review.json', 'c7b8a8bb4a079c954de1f834d65c6335b62c8b63205b4bc084e4e3802c1459f8'))
old_context = json.loads(read(OLD / 'independent-v1/context-requirements.json', 'e6348d61901da19d7e0717fea18faf539da2adba6fee50fa5eeb73d5bdf94d37'))
yes('prior review remains source-only 51 checks and121 negatives', old_review['check_count'] == 51 and old_review['negative_case_count'] == 121 and old_review['source_review_passed'] is True and old_review['full_port_complete'] is False)

removed = """    for name in CONTEXT_HELPER_KEYS + ('held_helper_root',):
        ref = FIXED[name]
        need(ref['path'] not in added, 'distinct new explicit helper/control paths')
        added[ref['path']] = ref['sha256']
    need(len(added) == 6 and not (set(added) & set(old_inputs)), 'six fresh additive source obligations')
"""
replacements = [
    (removed, "    need(len(added) == 1 and not (set(added) & set(old_inputs)), 'one fresh operational helper obligation')\n"),
    ("len(result['source_inputs']) == 898", "len(result['source_inputs']) == 893"),
    ("'old_source_input_count': 892, 'new_source_input_count': 898, 'added_explicit_source_pins': added,", "'old_source_input_count': 892, 'new_source_input_count': 893, 'added_explicit_source_pins': added,\n        'offline_helper_clearance_provenance': {name: dict(FIXED[name]) for name in CONTEXT_HELPER_KEYS + ('held_helper_root',)},"),
]
expected_source = old_source.decode('ascii')
for before, after in replacements:
    yes('declared source edit occurs once: ' + before.splitlines()[0], expected_source.count(before) == 1)
    expected_source = expected_source.replace(before, after)
yes('exact three local source replacements and no other change', expected_source.encode('ascii') == new_source)
old_tree, new_tree = ast.parse(old_source), ast.parse(new_source)
old_functions = {n.name: ast.get_source_segment(old_source.decode(), n) for n in old_tree.body if isinstance(n, ast.FunctionDef)}
new_functions = {n.name: ast.get_source_segment(new_source.decode(), n) for n in new_tree.body if isinstance(n, ast.FunctionDef)}
yes('only plan/build functions change; every dependency helper byte conserved', set(old_functions) == set(new_functions) and {k for k in old_functions if old_functions[k] != new_functions[k]} == {'_plan', 'build'})
yes('no new imports or operational entrypoint', all(isinstance(n, (ast.Import, ast.Assign, ast.FunctionDef)) or isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant) and type(n.value.value) is str for n in new_tree.body) and [n.names[0].name for n in new_tree.body if isinstance(n, ast.Import)] == ['ast', 'copy', 'hashlib', 'json', 'math', 're'])
ns = {'__name__': 'independent_pure_893_route_builder'}
exec(compile(new_tree, str(Q / 'build.draft01.py'), 'exec'), ns)
old_ns = {'__name__': 'independent_pure_898_route_baseline'}
exec(compile(old_tree, str(OLD / 'build.draft02.py'), 'exec'), old_ns)
yes('all nine fixed offline inputs and all future targets unchanged', ns['FIXED'] == old_ns['FIXED'] and ns['TARGETS'] == old_ns['TARGETS'] and len(ns['FIXED']) == 9)
fixed, targets = ns['FIXED'], ns['TARGETS']
metadata = {ref['path']: read(ref['path'], ref['sha256']) for ref in fixed.values()}
old_held = {k: read(ref['path'], ref['sha256']) for k, ref in old_review['held_files'].items()}
readers = {}
for path, h in old_context['checked_files'].items():
    if path.endswith('.py'):
        readers[path] = read(path, h)
mat_path = str(E / 'persistent-string-promotion-boundary-builder-source-v8/materialize_boundary.py')
guard_path = fixed['old_guard']['path']
outer_path = fixed['old_outer']['path']
mat = readers[mat_path]
guard = readers[guard_path]

guarded = False
forbidden_events = []
def audit(event, args):
    if guarded and (event == 'open' or event.startswith(('os.', 'socket.', 'subprocess.', 'ctypes.'))):
        forbidden_events.append(event)
        raise AssertionError('pure call side effect: ' + event)
sys.addaudithook(audit)
guarded = True
before_metadata = dict(metadata)
result = ns['build'](metadata)
baseline = old_ns['build'](metadata)
yes('baseline pure build still matches every frozen898 held buffer', all(baseline['files'][targets[k]] == old_held[k] for k in targets))
yes('input buffers unchanged and public output domain exact', metadata == before_metadata and set(result) == {'files', 'report'} and set(result['files']) == set(targets.values()) and all(type(v) is bytes for v in result['files'].values()))
old_plan = json.loads(metadata[fixed['old_plan']['path']])
previous_plan = json.loads(old_held['plan'])
plan = json.loads(result['files'][targets['plan']])
offline_keys = ['helper', 'helper_manifest', 'helper_freeze', 'helper_peer', 'held_helper_root']
offline = {k: dict(fixed[k]) for k in offline_keys}
excluded_paths = {r['path'] for r in offline.values()}
yes('five offline repair paths are distinct and absent from original892', len(excluded_paths) == 5 and excluded_paths.isdisjoint(old_plan['source_inputs']))
expected_plan = copy.deepcopy(previous_plan)
for path in excluded_paths:
    del expected_plan['source_inputs'][path]
yes('new plan equals frozen898 plan minus exactly five runtime leaves', plan == expected_plan and encode(plan) == result['files'][targets['plan']])
expected_inputs = dict(old_plan['source_inputs'])
expected_inputs[targets['helper']] = fixed['helper']['sha256']
yes('runtime source map exactly allold892 plus operationalhelper only', len(old_plan['source_inputs']) == 892 and len(expected_inputs) == 893 and plan['source_inputs'] == expected_inputs)
yes('five new offline paths excluded; four new descriptive slots retained', excluded_paths.isdisjoint(plan['source_inputs']) and all(plan['historical_representation']['source_clearance_context'][k] == fixed[k] for k in offline_keys[:-1]))
yes('all old context evidence remains selected and provider context unchanged', all(plan['source_inputs'].get(r['path']) == r['sha256'] for r in old_plan['historical_representation']['source_clearance_context'].values()) and all(plan['historical_representation']['source_clearance_context'][k] == old_plan['historical_representation']['source_clearance_context'][k] for k in ['provider_manifest', 'provider_freeze', 'provider_peer']))
yes('both plan semantic schemas unchanged and18 anchors remain null', plan['schema'] == old_plan['schema'] and plan['source_root_review_schema'] == old_plan['source_root_review_schema'] and len(plan['actual_anchors']) == 18 and all(v is None for v in plan['actual_anchors'].values()))
yes('helper output still exact reviewedce4 bytes', result['files'][targets['helper']] == old_held['helper'] == metadata[fixed['helper']['path']])
old_plan_sha, new_plan_sha = sha(old_held['plan']), sha(result['files'][targets['plan']])
yes('old outer has exactly one active plan hash literal', old_held['outer'].count(old_plan_sha.encode()) == 1)
expected_outer = old_held['outer'].replace(old_plan_sha.encode(), new_plan_sha.encode())
yes('new outer changes only the dependent plan hash from immutable898 output', result['files'][targets['outer']] == expected_outer)
old_outer_sha, new_outer_sha = sha(old_held['outer']), sha(expected_outer)
yes('old guard has exactly one active plan and outer hash literal', old_held['guard'].count(old_plan_sha.encode()) == old_held['guard'].count(old_outer_sha.encode()) == 1)
expected_guard = old_held['guard'].replace(old_plan_sha.encode(), new_plan_sha.encode()).replace(old_outer_sha.encode(), new_outer_sha.encode())
yes('new guard changes only dependent plan/outer hash literals', result['files'][targets['guard']] == expected_guard)
yes('new report exposes five offline descriptor copies without runtime additions', result['report']['offline_helper_clearance_provenance'] == offline and result['report']['added_explicit_source_pins'] == {targets['helper']: fixed['helper']['sha256']} and result['report']['new_source_input_count'] == 893)
yes('future authority and placement remain pending', all(result['report'][k] is None for k in ['actual_target_placement_record', 'canonical_helper_source_clearance', 'future_materializer_source_and_reviews']) and all(result['report'][k]['sha256'] is None for k in ['future_combined_root', 'future_combined_peer']) and all(result['report'][k] is False for k in ['future_combined_or_runtime_clearance_issued', 'execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete']))

# Finite direct-reader survey, including the new held operational sources.
readers['held/helper-v14'] = result['files'][targets['helper']]
readers['held/guard-v14'] = result['files'][targets['guard']]
readers['held/outer-v14'] = result['files'][targets['outer']]
key_survey = {}
for role, raw in readers.items():
    constants = [n.value for n in ast.walk(ast.parse(raw)) if isinstance(n, ast.Constant) and type(n.value) is str]
    key_survey[role] = {k: sum(k in s for s in constants) for k in ['source_clearance_context', 'helper_manifest', 'helper_freeze', 'helper_peer']}
yes('no direct context or repair-evidence key reader in finite13 source set', len(readers) == 13 and all(n == 0 for counts in key_survey.values() for n in counts.values()))

def assignment(raw, name):
    return next(n.value for n in ast.parse(raw).body if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == name)
def function(raw, name):
    return next(n for n in ast.parse(raw).body if isinstance(n, ast.FunctionDef) and n.name == name)
def required_expression(raw, name):
    return next(n.value for n in ast.walk(function(raw, name)) if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name) and n.targets[0].id == 'required')
sources = ast.literal_eval(assignment(mat, 'SOURCES'))
helpers = ast.literal_eval(assignment(guard, 'HELPERS'))
roles = ['plan', 'guard', 'outer', 'source_peer', 'prepared_context', 'prepared_context_root', 'prepared_context_peer']
future_roles = {k: {'path': row[0], 'sha256': row[1]} for k, row in sources.items()}
for k in ['plan', 'guard', 'outer']:
    future_roles[k] = {'path': targets[k], 'sha256': sha(result['files'][targets[k]])}
# The future peer hash is a fictional marker in memory only. No peer/review
# artifact is issued, and the report replaces this marker with null.
future_roles['source_peer'] = {'path': ns['FUTURE_COMBINED_PEER'], 'sha256': 'd' * 64}
env = {'plan': plan, 'guard': {'HELPERS': helpers}, 'Path': Path, 'CLOUD': str(C), 'str': str,
       'ref': lambda k: dict(future_roles[k])}
mat_required = eval(compile(ast.Expression(required_expression(mat, 'source_closure')), '<isolated-MAT-required-map-expression>', 'eval'), {'__builtins__': {}, **env})
gate = {'guard': future_roles['guard'], 'source_peer_review': future_roles['source_peer']}
guard_env = {'plan': plan, 'gate': gate, 'HELPERS': helpers, 'CLOUD': C, 'str': str,
             'V7_PLAN': Path(targets['plan']), 'V7_PLAN_SHA': new_plan_sha,
             'V7_OUTER': Path(targets['outer']), 'V7_OUTER_SHA': new_outer_sha}
guard_required = eval(compile(ast.Expression(required_expression(guard, 'v7_source_authority')), '<isolated-guard-required-map-expression>', 'eval'), {'__builtins__': {}, **guard_env})

def merge_checked(*maps):
    merged = {}
    for mapping in maps:
        for path, h in mapping.items():
            assert path not in merged or merged[path] == h, 'conflicting duplicate runtime descriptor'
            merged[path] = h
    return merged
direct = {future_roles[k]['path']: future_roles[k]['sha256'] for k in roles}
helper_map = {str(C / (n + '.py')): h for n, h in helpers.items()}
expected_union = merge_checked(expected_inputs, direct, helper_map)
yes('isolated MAT expression equals explicit complete required union901', mat_required == expected_union and len(mat_required) == 901)
yes('guard minimum898 is subset of MAT901 with identical digests', len(guard_required) == 898 and all(mat_required.get(p) == h for p, h in guard_required.items()))
yes('seven direct roles absent from plan; linux_job overlaps but snapshot helper adds one', len(set(direct) - set(expected_inputs)) == 7 and len(set(helper_map) - set(expected_inputs) - set(direct)) == 1 and str(C / 'linux_job.py') in expected_inputs)
yes('all plan modules and unchanged migration/observed closure remain covered', all(mat_required.get(r['path']) == r['sha256'] for r in plan['modules'].values()) and all(mat_required.get(sources[k][0]) == sources[k][1] for k in ['source_migration', 'observed_input_closure']))
yes('runtime required union excludes all five offline repair leaves and root self-cycle', excluded_paths.isdisjoint(mat_required) and ns['FUTURE_COMBINED_ROOT'] not in mat_required)
mat_closure_text = ast.get_source_segment(mat.decode(), function(mat, 'source_closure'))
guard_authority_text = ast.get_source_segment(guard.decode(), function(guard, 'v7_source_authority'))
yes('MAT and guard authenticate every combined-root checked-map extra', "memory.map(root['checked_files'])" in mat_closure_text and "bound.map(review['checked_files'])" in guard_authority_text)
yes('MAT and guard do not recurse into current peer checked_files', "peer['checked_files']" not in mat_closure_text and "peer['checked_files']" not in guard_authority_text)

# This is a tested construction obligation for a future combined review, not a
# claim that existing runtime subset predicates already enforce exactness.
def exact_union(candidate):
    assert type(candidate) is dict and candidate == expected_union
    assert excluded_paths.isdisjoint(candidate)
    return True
yes('proposed exact-union check accepts only in-memory complete fixture', exact_union(dict(expected_union)))
for p in expected_union:
    broken = dict(expected_union); del broken[p]
    no('every901 required entry omitted individually', lambda m=broken: exact_union(m))
for p in excluded_paths:
    extra = dict(expected_union); extra[p] = 'e' * 64
    yes('existing subset predicate permits an offline extra: ' + p, all(extra.get(k) == h for k, h in mat_required.items()))
    no('allfive offline extras rejected by explicit exact union', lambda m=extra: exact_union(m))
for p in [ns['FUTURE_COMBINED_ROOT'], str(Q / 'source-manifest.json'), sources['source_root'][0]]:
    extra = dict(expected_union); extra[p] = 'e' * 64
    no('foreign audit or root-cycle extra rejected by exact union', lambda m=extra: exact_union(m))
for k in roles:
    broken = dict(expected_union); broken[future_roles[k]['path']] = '0' * 64
    no('direct required role digest mismatch', lambda m=broken: exact_union(m))
no('overlap digest conflict rejected by construction', lambda: merge_checked(expected_inputs, {str(C / 'linux_job.py'): '0' * 64}))

for role, ref in fixed.items():
    missing = dict(metadata); del missing[ref['path']]
    no('missing fixed offline source input', lambda m=missing: ns['build'](m))
    bad = dict(metadata); bad[ref['path']] += b'\n'
    no('fixed offline source input corrupted', lambda m=bad: ns['build'](m))
for path in [targets['helper'], ns['FUTURE_COMBINED_ROOT'], str(Q / 'foreign.json')]:
    bad = dict(metadata); bad[path] = b'{}'
    no('extra public metadata input rejected', lambda m=bad: ns['build'](m))
snapshot = copy.deepcopy(result)
def mutate(value):
    if type(value) is dict:
        for child in list(value.values()):
            mutate(child)
        value['fictional_mutation'] = True
    elif type(value) is list:
        for child in list(value):
            mutate(child)
        value.append('fictional_mutation')
mutate(result)
yes('recursive mutation including new offline descriptors cannot affect constants or next build', ns['build'](metadata) == snapshot and ns['FIXED'] == old_ns['FIXED'])
yes('no forbidden side-effect audit event occurred', forbidden_events == [])
guarded = False
result = snapshot

# Read only the author's held metadata copies, never proposed target paths.
held_filenames = {'helper': 'recovery_operational_v14.py', 'plan': 'plan-v14.json', 'outer': 'outer-v14.py', 'guard': 'guard-v14.py'}
held_descriptors = {}
for k, name in held_filenames.items():
    predicted = result['files'][targets[k]]
    raw = read(Q / 'held' / name, sha(predicted))
    yes('actual held bytes match independent derivative: ' + k, raw == predicted)
    held_descriptors[k] = {'path': str(Q / 'held' / name), 'sha256': sha(raw), 'bytes': len(raw)}
with Path(__file__).open('rb') as stream:
    raw = stream.read(16 * 2**20 + 1)
assert len(raw) <= 16 * 2**20
checked[str(Path(__file__))] = sha(raw)
future_roles['source_peer']['sha256'] = None
resolved_predictions = dict(expected_union)
del resolved_predictions[ns['FUTURE_COMBINED_PEER']]
yes('finite union recipe is900 predicted pins plus one typed pending peer', len(resolved_predictions) == 900 and len(expected_union) == 901 and excluded_paths.isdisjoint(resolved_predictions) and ns['FUTURE_COMBINED_ROOT'] not in resolved_predictions)
recipe = {
    'schema': 'promotion_v13_g7_893_route_combined_runtime_union_recipe_v1',
    'status': 'pending_observed_current_peer_descriptor_and_source_placement',
    'reader_sources': {mat_path: checked[mat_path], guard_path: checked[guard_path]},
    'reader_anchors': {'MAT_source_closure_required_map_lines': [203, 206], 'guard_v7_source_authority_required_map_lines': [1731, 1735]},
    'formula': 'new plan.source_inputs UNION direct(plan,guard,outer,source_peer,prepared_context,prepared_context_root,prepared_context_peer) UNION guard.HELPERS; reject every conflicting duplicate',
    'expected_complete_distinct_count': 901,
    'resolved_content_pin_predictions': dict(sorted(resolved_predictions.items())),
    'resolved_content_pin_count': 900,
    'pending_descriptors': [{'role': 'current_combined_source_peer', 'path': ns['FUTURE_COMBINED_PEER'], 'sha256': None, 'required_observation': 'actual immutable concrete peer bytes after source placement; no invented hash'}],
    'future_operational_content_predictions': {k: {'path': targets[k], 'sha256': sha(result['files'][targets[k]]), 'held_evidence': held_descriptors[k]} for k in targets},
    'excluded_offline_repair_paths': sorted(excluded_paths),
    'excluded_current_root_self_path': ns['FUTURE_COMBINED_ROOT'],
    'completion_rules': [
        'Authenticate actual immutable current peer bytes at the exact pending path before filling its digest.',
        'Verify the four operational source placements against the held-content predictions.',
        'Merge exactly the900 predicted entries and one observed peer entry with collision equality; require901 distinct entries.',
        'Require exact checked_files equality for the future combined runtime root: no omitted entry, no extra entry, no five offline repair paths, no current-root self hash.',
        'Keep audit evidence and its maps separate from this runtime checked_files map; do not recursively copy offline checked maps.',
        'If MAT support roles or the selected plan change, derive and review a fresh union recipe instead of using these counts.',
        'Preserve all independently required historical/base/recipe/archive and binding/history selections outside this combined-source map.',
    ],
    'meaning_of_resolved': 'Values are derived from pinned metadata and held output buffers. This review did not read or stat physical selected payload leaves, observe future source placement, or authenticate a future peer.',
    'complete_runtime_checked_files_map_issued': False,
    'actual_source_placement_observed': False, 'future_peer_bytes_observed': False,
    'source_only': True, 'execution_authorization': False, 'runtime_admission': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
recipe_raw = encode(recipe)
with (I / 'combined-runtime-union-recipe.json').open('xb') as stream:
    stream.write(recipe_raw)
recipe_ref = {'path': str(I / 'combined-runtime-union-recipe.json'), 'sha256': sha(recipe_raw), 'bytes': len(recipe_raw)}
checked[recipe_ref['path']] = recipe_ref['sha256']
report = {
    'schema': 'promotion_v13_g7_893_route_independent_source_review_v1',
    'source_review_passed': True, 'blocking_findings': [],
    'builder': {'path': str(Q / 'build.draft01.py'), 'sha256': new_source_sha, 'bytes': len(new_source)},
    'prior_898_source_review': {'path': str(OLD / 'independent-v1/review.json'), 'sha256': checked[str(OLD / 'independent-v1/review.json')]},
    'held_files': held_descriptors,
    'checks': checks, 'check_count': len(checks), 'negative_case_counts': negative_counts, 'negative_case_count': sum(negative_counts.values()),
    'checked_files': dict(sorted(checked.items())), 'direct_context_key_survey': key_survey,
    'plan_input_conservation': {'original': 892, 'new': 893, 'all_original_pairs_retained': True, 'only_new_runtime_leaf': {'path': targets['helper'], 'sha256': fixed['helper']['sha256']}},
    'offline_repair_provenance': offline,
    'combined_runtime_union_recipe': recipe_ref,
    'combined_runtime_map_obligation': {
        'formula': 'new plan.source_inputs UNION seven direct MAT roles UNION guard.HELPERS, with every duplicate digest equal',
        'expected_distinct_count_if_support_unchanged': 901,
        'guard_required_subset_count': 898,
        'direct_roles': {k: future_roles[k] for k in roles}, 'helper_map': helper_map,
        'offline_five_excluded': sorted(excluded_paths),
        'exactness_must_be_enforced_by_future_combined_review_construction': True,
        'existing_runtime_predicates_require_subset_and_then_read_all_extras': True,
        'future_actual_combined_review_verified': False,
        'future_peer_digest_pending': True,
        'not_total_capture_selection': True,
        'separate_unchanged_reads': 'Historical base-plan/source/recipe checked maps, historical archive source reviews, Python, binding/history/representation leaves and other current MAT role reads remain separately required. Their selection is not replaced by the901 combined-source map.',
    },
    'reader_scope': 'Finite13 direct source readers: ten previously inspected pinned readers plus new held helper/guard/outer. No direct context/evidence-key reader found. Only isolated required-map dictionary AST expressions were evaluated; no operational function or module was executed.',
    'context_scope': 'Descriptive helper context names held repair provenance; active modules.recovery names future helperV14. The five offline metadata leaves remain authenticated builder inputs and offline review evidence, but are not new runtime selections.',
    'fictional_union_tests': 'One future peer digest exists only as an in-memory marker for cardinality/exactness tests. This report records its actual digest as null and issues no current peer/root authority.',
    'audit_guard_events': forbidden_events,
    'actual_target_writes': False, 'canonical_source_or_provider_or_runtime_executed': False,
    'future_combined_clearance_issued': False, 'execution_authorization': False,
    'runtime_admission': False, 'proof_credit': False, 'proof_acceptance': False, 'full_port_complete': False,
}
raw = encode(report)
with (I / 'review.json').open('xb') as stream:
    stream.write(raw)
print(json.dumps({'review_sha256': sha(raw), 'union_recipe': recipe_ref, 'checks': len(checks), 'negative_cases': sum(negative_counts.values()), 'metadata_pins': len(checked), 'held_files': held_descriptors, 'future_actual_combined_review_verified': False, 'full_port_complete': False}, sort_keys=True))
