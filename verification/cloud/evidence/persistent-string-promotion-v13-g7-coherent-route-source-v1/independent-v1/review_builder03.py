"""Independent finite metadata review. Only the pure builder is executed.

Operational helper/guard/outer sources are parsed or compared, never imported.
Generated future-path bytes remain in memory; only this peer's report is written.
"""
import ast
import builtins
import copy
import hashlib
import json
import math
import re
import sys
from pathlib import Path

I = Path(__file__).parent
Q = I.parent
C = Path('/workspace/conleche-to-hol-rocq/verification/cloud')
E = C / 'evidence'
G = E / 'persistent-string-promotion-v13-g7-anchor-key-repair-source-v1'
checked = {}
checks = []
rejections = []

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

def no(label, call):
    try:
        call()
    except (ValueError, KeyError, TypeError, AttributeError, RecursionError):
        rejections.append(label)
    else:
        raise AssertionError('accepted invalid fictional metadata: ' + label)

source_sha = '2c29b08ee103b155864c291d13fa9e70602363e50b714e6bbe248c315ae74397'
source = read(Q / 'build.draft02.py', source_sha)
yes('selected builder is exactly 16790 bytes', len(source) == 16790)
baseline_source = read(Q / 'build.draft01.py', 'ae5348ce815ac0c26ea77c87e0ec5f2701eba2aa140cc03daaa2b4dd2bd2a5c2')
before_line = b"'held_candidate_root': FIXED['held_helper_root'],"
after_line = b"'held_candidate_root': dict(FIXED['held_helper_root']),"
yes('draft02 is exactly one returned-descriptor copy hardening', baseline_source.count(before_line) == 1 and baseline_source.replace(before_line, after_line) == source)
tree = ast.parse(source)
yes('builder imports exactly six inert standard-library modules',
    [a.name for n in tree.body if isinstance(n, ast.Import) for a in n.names]
    == ['ast', 'copy', 'hashlib', 'json', 'math', 're'])
yes('builder has no from-import or executable top-level entrypoint',
    all(isinstance(n, (ast.Import, ast.Assign, ast.FunctionDef)) or
        isinstance(n, ast.Expr) and isinstance(n.value, ast.Constant) and type(n.value.value) is str
        for n in tree.body))
yes('builder contains no filesystem process or dynamic-execution interface',
    not ({n.id for n in ast.walk(tree) if isinstance(n, ast.Name)} &
         {'open', 'eval', 'exec', 'compile', '__import__', 'getattr', 'globals', 'locals', 'os', 'sys', 'pathlib', 'subprocess', 'socket'}))

ns = {'__name__': 'independent_pure_route_builder'}
exec(compile(tree, str(Q / 'build.draft02.py'), 'exec'), ns)
fixed = ns['FIXED']
expected_fixed = {
    'old_helper': (E / 'persistent-string-promotion-recovery-gate-source-v13/recovery_operational_v13.py', 'e9c7341963134cadde79b32db7d5b793f3361e2fae1c294004fe6cdbad8db588'),
    'old_plan': (C / 'persistent-string-promotion-launcher-candidate-v13.json', '0b5b53e90042105894db501fe680c4f648dcb22995915644aafa3b655182e498'),
    'old_outer': (E / 'launch-persistent-string-promotion-actual-v13.py', 'ae8e2d2d2c0b3c24b97c331fddda7179f664b712fc6a6111a2d39663a5d0f330'),
    'old_guard': (E / 'run-persistent-string-promotion-guard-v13.py', '582b357bbee221320917326624de9dd4eefdd2319884935e653c819343e589f1'),
    'helper': (G / 'recovery_operational_v13.candidate.py', 'ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd'),
    'helper_manifest': (G / 'source-manifest.json', 'a97111bc8821f427470de9ea5d15200f82cad7bce4e76b5771c6a1f2435af9ea'),
    'helper_freeze': (G / 'freeze.json', '00835e3ba3a5390e5f70790c322d06e197bc9bd000dd35dcc36b7ec3c582697e'),
    'helper_peer': (G / 'independent-v1/final-review.json', 'e734e2940f527868b561deec0ca7973b4f1e2a0091092e9e7d102d8cc3c75a9f'),
    'held_helper_root': (C / 'persistent-string-promotion-v13-g7-anchor-key-repair-root-source-review-v1.json', '90fabf589cdeb5f728e1e65e56de567bd38590885d3a4278206901217cd1f5a8'),
}
yes('nine exact independently named source and repair pins', fixed == {
    k: {'path': str(p), 'sha256': h} for k, (p, h) in expected_fixed.items()})
metadata = {str(p): read(p, h) for p, h in expected_fixed.values()}
original_metadata = dict(metadata)
docs = {name: json.loads(metadata[fixed[name]['path']]) for name in
        ['old_plan', 'helper_manifest', 'helper_freeze', 'helper_peer', 'held_helper_root']}
held_spec = {
    'helper': ('recovery_operational_v14.py', 'ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd', 208248),
    'plan': ('plan-v14.json', 'e64238f7f87318737bece2273068ea4c7d1af9ee688280a2dfdac444a564bea0', 168567),
    'outer': ('outer-v14.py', '49be1ce264f7a3a7defc10fa7d3e051a78231146f308d688f9d15edafd86de7c', 220373),
    'guard': ('guard-v14.py', '3e8dbddbbfe0284803e7f5fc140e2a26aab182e91fa95a02eb4cf6bb6fb3e814', 155442),
}
held = {k: read(Q / 'held' / filename, h) for k, (filename, h, _) in held_spec.items()}
expected_targets = {
    'helper': str(E / 'persistent-string-promotion-recovery-gate-source-v14/recovery_operational_v14.py'),
    'plan': str(C / 'persistent-string-promotion-launcher-candidate-v14.json'),
    'outer': str(E / 'launch-persistent-string-promotion-actual-v14.py'),
    'guard': str(E / 'run-persistent-string-promotion-guard-v14.py'),
}
yes('four future paths are fixed distinct proposals', ns['TARGETS'] == expected_targets and len(set(expected_targets.values())) == 4)

# A failing audit guard is active only around pure APIs. Bounded reads above and
# final peer report writes below occur outside this guarded interval.
guard_active = False
forbidden_audit_events = []
def audit(event, args):
    if guard_active and (event == 'open' or event.startswith(('os.', 'subprocess.', 'socket.', 'ctypes.'))):
        forbidden_audit_events.append(event)
        raise AssertionError('pure builder attempted side effect: ' + event)
sys.addaudithook(audit)
guard_active = True
result = ns['build'](metadata)
again = ns['build'](metadata)
yes('pure builder deterministic bytes and report across independent calls', result == again)
yes('caller metadata dictionary and immutable buffers unchanged', metadata == original_metadata and all(type(v) is bytes for v in metadata.values()))
yes('builder returns exact files/report object and four output buffers', set(result) == {'files', 'report'} and set(result['files']) == set(expected_targets.values()) and all(type(v) is bytes for v in result['files'].values()))
for role, path in expected_targets.items():
    raw = result['files'][path]
    filename, h, size = held_spec[role]
    yes('held output exact byte identity: ' + role, raw == held[role] and sha(raw) == h and len(raw) == size)
    yes('report predicted descriptor exact: ' + role, result['report']['predicted_output_content'][role] == {'path': path, 'sha256': h, 'bytes': size})

old_plan = docs['old_plan']
new_plan = json.loads(held['plan'])
old_inputs, new_inputs = old_plan['source_inputs'], new_plan['source_inputs']
context_keys = ['helper', 'helper_manifest', 'helper_freeze', 'helper_peer']
added = {expected_targets['helper']: held_spec['helper'][1]}
added.update({fixed[name]['path']: fixed[name]['sha256'] for name in context_keys + ['held_helper_root']})
yes('all 892 original source map pairs retained without overwrite', len(old_inputs) == 892 and all(new_inputs.get(p) == h for p, h in old_inputs.items()))
yes('exact six fresh explicit source leaves; no recursively expanded map', len(added) == 6 and set(added).isdisjoint(old_inputs) and new_inputs == old_inputs | added and len(new_inputs) == 898)
yes('all seven old context leaves retained as historical obligations', all(new_inputs.get(v['path']) == v['sha256'] for v in old_plan['historical_representation']['source_clearance_context'].values()))
yes('active helper is future canonical descriptor; held provenance is separate', new_plan['modules']['recovery'] == {'path': expected_targets['helper'], 'sha256': held_spec['helper'][1]} and new_plan['historical_representation']['source_clearance_context']['helper'] == fixed['helper'])
yes('four descriptive helper context slots bind actual held evidence', all(new_plan['historical_representation']['source_clearance_context'][k] == fixed[k] for k in context_keys))
provider_keys = ['provider_freeze', 'provider_manifest', 'provider_peer']
yes('three provider context slots remain identical', all(new_plan['historical_representation']['source_clearance_context'][k] == old_plan['historical_representation']['source_clearance_context'][k] for k in provider_keys))
restored = copy.deepcopy(new_plan)
restored['modules']['recovery'] = copy.deepcopy(old_plan['modules']['recovery'])
restored['source_root_review_path'] = old_plan['source_root_review_path']
for k in context_keys:
    restored['historical_representation']['source_clearance_context'][k] = copy.deepcopy(old_plan['historical_representation']['source_clearance_context'][k])
for p in added:
    del restored['source_inputs'][p]
yes('inverse narrow plan changes recover every old field and value exactly', restored == old_plan)
yes('plan retains semantic V13 schemas', new_plan['schema'] == 'persistent_string_promotion_recovery_source_plan_v13' and new_plan['source_root_review_schema'] == 'persistent_string_promotion_recovery_root_source_review_v13')
yes('all eighteen actual anchors remain null and all admission flags false', len(new_plan['actual_anchors']) == 18 and all(v is None for v in new_plan['actual_anchors'].values()) and all(new_plan[k] is False for k in ['ready', 'execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete']))
yes('new combined review is only a pending path', new_plan['source_root_review_path'] == str(C / 'persistent-string-promotion-recovery-root-source-review-v14.json'))
yes('future plan dispatcher and current combined reviews excluded from source map', not (set(expected_targets[k] for k in ['plan', 'outer', 'guard']) | {ns['FUTURE_COMBINED_ROOT'], ns['FUTURE_COMBINED_PEER']}) & set(new_inputs))
yes('sorted two-space newline JSON conserved', held['plan'] == (json.dumps(new_plan, sort_keys=True, indent=2, allow_nan=False) + '\n').encode())
bad, good = b"V13_G7_ANCHORS['source_root']", b"V13_G7_ANCHORS['root_source']"
old_helper = metadata[fixed['old_helper']['path']]
yes('held helper differs from canonical old bytes by one key only', old_helper.count(bad) == 1 and old_helper.replace(bad, good) == held['helper'])
yes('scope tag source_root_checked remains unchanged', b'archive87576.source_root_checked' in held['helper'])

def assignment_values(raw):
    return {n.targets[0].id: n.value for n in ast.parse(raw).body if isinstance(n, ast.Assign) and len(n.targets) == 1 and isinstance(n.targets[0], ast.Name)}

def mask_rhs(raw, names):
    text = raw.decode('ascii')
    nodes = assignment_values(raw)
    lines = text.splitlines(keepends=True)
    offsets = [sum(len(line) for line in lines[:i]) for i in range(len(lines) + 1)]
    spans = [(offsets[nodes[k].lineno - 1] + nodes[k].col_offset,
              offsets[nodes[k].end_lineno - 1] + nodes[k].end_col_offset, k) for k in names]
    for begin, end, name in sorted(spans, reverse=True):
        text = text[:begin] + '<INDEPENDENT_RHS:' + name + '>' + text[end:]
    return text

for role, changes in [('outer', {'V7_PLAN', 'V7_PLAN_SHA'}), ('guard', {'V7_PLAN', 'V7_PLAN_SHA', 'V7_OUTER', 'V7_OUTER_SHA', 'V7_REVIEW', 'V7_MODULES'})]:
    old = metadata[fixed['old_' + role]['path']]
    new = held[role]
    oa, na = assignment_values(old), assignment_values(new)
    yes(role + ' top-level assignment domain conserved', set(oa) == set(na))
    actual_changes = {k for k in oa if ast.dump(oa[k], include_attributes=False) != ast.dump(na[k], include_attributes=False)}
    yes(role + ' exact allowed assignment RHS AST change set', actual_changes == changes)
    yes(role + ' every byte outside named RHS spans conserved', mask_rhs(old, changes) == mask_rhs(new, changes))
    def definitions(raw):
        text = raw.decode('ascii')
        return [(n.name, ast.get_source_segment(text, n)) for n in ast.parse(raw).body if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef, ast.ClassDef))]
    yes(role + ' all function and class bytes conserved', definitions(old) == definitions(new))
    eval_constants = {'CLOUD': C}
    value = lambda key: eval(compile(ast.Expression(na[key]), '<literal-constant-only>', 'eval'), {'__builtins__': {}}, eval_constants)
    yes(role + ' plan path and hash join exact held bytes', str(value('V7_PLAN')) == expected_targets['plan'] and value('V7_PLAN_SHA') == sha(held['plan']))
    if role == 'guard':
        yes('guard outer path and hash join exact held bytes', str(value('V7_OUTER')) == expected_targets['outer'] and value('V7_OUTER_SHA') == sha(held['outer']))
        yes('guard fixed review path joins new plan pending path', str(value('V7_REVIEW')) == new_plan['source_root_review_path'])
        yes('guard exact four modules equal new plan modules', ast.literal_eval(na['V7_MODULES']) == new_plan['modules'] and len(new_plan['modules']) == 4)

report = result['report']
yes('no current canonical placement clearance or MAT asserted', all(report[k] is None for k in ['actual_target_placement_record', 'canonical_helper_source_clearance', 'future_materializer_source_and_reviews']))
yes('both future combined hashes remain null', all(report[k]['sha256'] is None for k in ['future_combined_root', 'future_combined_peer']))
yes('no execution or proof admission asserted', all(report[k] is False for k in ['proposed_paths_observed_absent_or_reserved', 'future_combined_or_runtime_clearance_issued', 'provider_or_source_module_executed', 'execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete']))

# Public build admission rejects malformed or unauthenticated buffers. Semantic
# helper negatives below use copied in-memory documents, never forged root files.
for name, ref in fixed.items():
    missing = dict(metadata); del missing[ref['path']]
    no('build missing fixed input ' + name, lambda m=missing: ns['build'](m))
    changed = dict(metadata); changed[ref['path']] += b'\n'
    no('build corrupt fixed bytes ' + name, lambda m=changed: ns['build'](m))
    changed = dict(metadata); changed[ref['path']] = bytearray(changed[ref['path']])
    no('build mutable bytearray ' + name, lambda m=changed: ns['build'](m))
for key in [str(Q / 'fictional-extra-metadata.json'), expected_targets['helper'], ns['FUTURE_COMBINED_ROOT']]:
    extra = dict(metadata); extra[key] = b'{}'
    no('build extra foreign or future path ' + key, lambda m=extra: ns['build'](m))
no('build list in place of metadata map', lambda: ns['build'](list(metadata)))
class DictSubclass(dict):
    pass
no('build mutable subclass of mapping', lambda: ns['build'](DictSubclass(metadata)))
too_big = dict(metadata); too_big[fixed['old_plan']['path']] = b' ' * (16 * 2**20 + 1)
no('build per-leaf byte cap', lambda: ns['build'](too_big))
old_cap = ns['METADATA_CAP']; ns['METADATA_CAP'] = sum(map(len, metadata.values())) - 1
no('aggregate metadata cap with otherwise authentic fixed bytes', lambda: ns['build'](metadata))
ns['METADATA_CAP'] = old_cap
for label, raw in [
    ('duplicate root key', b'{"x":1,"x":2}'), ('duplicate nested key', b'{"x":{"a":1,"a":2}}'),
    ('NaN token', b'{"x":NaN}'), ('positive infinity token', b'{"x":Infinity}'), ('negative infinity token', b'{"x":-Infinity}'),
    ('overflow floating literal', b'{"x":1e999}'), ('invalid UTF8', b'{"x":"\xff"}'),
    ('trailing document', b'{}{}'), ('trailing comma', b'{"x":1,}'), ('list root', b'[]'), ('null root', b'null'),
    ('boolean root', b'true'), ('integer root', b'1'), ('string root', b'"x"'), ('mutable JSON buffer', bytearray(b'{}')),
    ('JSON byte cap', b' ' * (16 * 2**20 + 1)),
]:
    no('strict JSON ' + label, lambda b=raw: ns['strict_json'](b))
yes('strict JSON retains valid finite object shape', ns['strict_json'](b'{"x":[1,true,null,1.25]}') == {'x': [1, True, None, 1.25]})
good_descriptor = dict(fixed['helper'])
for path in ['/etc/passwd', str(C), str(C) + '//x', str(C) + '/./x', str(C) + '/../x', str(C) + '/x\\y', str(C) + '/x\x00y', str(C) + '/x/']:
    bad_ref = dict(good_descriptor); bad_ref['path'] = path
    no('descriptor canonical path ' + repr(path), lambda r=bad_ref: ns['descriptor'](r))
for h in ['0' * 63, 'A' * 64, 'g' * 64, '', None, 1]:
    bad_ref = dict(good_descriptor); bad_ref['sha256'] = h
    no('descriptor SHA ' + repr(h), lambda r=bad_ref: ns['descriptor'](r))
no('descriptor extra field', lambda: ns['descriptor'](good_descriptor | {'bytes': 1}))
no('descriptor missing digest', lambda: ns['descriptor']({'path': good_descriptor['path']}))

for name in ['helper_manifest', 'helper_freeze', 'helper_peer', 'held_helper_root']:
    for flag in ['execution_authorization', 'proof_acceptance', 'full_port_complete']:
        bad_docs = copy.deepcopy(docs); bad_docs[name][flag] = True
        no('held context cannot grant ' + name + '.' + flag, lambda d=bad_docs: ns['_validate_helper_context'](d))
    bad_docs = copy.deepcopy(docs); bad_docs[name]['schema'] = 'fictional_other_schema'
    no('held context fixed schema ' + name, lambda d=bad_docs: ns['_validate_helper_context'](d))
for name, field in [('helper_manifest', 'candidate'), ('helper_freeze', 'candidate'), ('helper_peer', 'candidate'), ('held_helper_root', 'held_candidate')]:
    bad_docs = copy.deepcopy(docs); bad_docs[name][field]['sha256'] = '0' * 64
    no('held candidate descriptor join ' + name, lambda d=bad_docs: ns['_validate_helper_context'](d))
for name, field in [('helper_manifest', 'source'), ('held_helper_root', 'source'), ('held_helper_root', 'independent_review'), ('helper_freeze', 'source_manifest')]:
    bad_docs = copy.deepcopy(docs); bad_docs[name][field]['sha256'] = '0' * 64
    no('held supporting descriptor join ' + name + '.' + field, lambda d=bad_docs: ns['_validate_helper_context'](d))
for name in ['helper_manifest', 'helper_peer', 'held_helper_root']:
    for role in ['helper', 'old_helper']:
        bad_docs = copy.deepcopy(docs); del bad_docs[name]['checked_files'][fixed[role]['path']]
        no('held checked map missing ' + name + '.' + role, lambda d=bad_docs: ns['_validate_helper_context'](d))
bad_docs = copy.deepcopy(docs); del bad_docs['held_helper_root']['checked_files'][fixed['helper_peer']['path']]
no('root checked map must bind final peer', lambda: ns['_validate_helper_context'](bad_docs))
for flag in ['runtime_admission', 'canonical_source_modified', 'combined_runtime_source_clearance_reissued', 'dependent_source_pins_retargeted']:
    bad_docs = copy.deepcopy(docs); bad_docs['held_helper_root'][flag] = True
    no('held root cannot claim ' + flag, lambda d=bad_docs: ns['_validate_helper_context'](d))
for flag in ['runtime_admission', 'canonical_source_executed', 'provider_or_runtime_or_proof_executed', 'actual_target_writes']:
    bad_docs = copy.deepcopy(docs); bad_docs['helper_peer'][flag] = True
    no('held peer cannot claim ' + flag, lambda d=bad_docs: ns['_validate_helper_context'](d))

new_helper = {'path': expected_targets['helper'], 'sha256': held_spec['helper'][1]}
for field, value in [('schema', 'v14'), ('source_root_review_schema', 'v14'), ('ready', True), ('actual_anchors', {}), ('actual_anchors', {str(i): None for i in range(19)})]:
    bad_plan = copy.deepcopy(old_plan); bad_plan[field] = value
    no('plan preserves closed semantic precondition ' + field + ':' + repr(value)[:30], lambda p=bad_plan: ns['_plan'](p, new_helper))
bad_plan = copy.deepcopy(old_plan); bad_plan['actual_anchors'][next(iter(bad_plan['actual_anchors']))] = 'invented'
no('plan rejects invented actual anchor', lambda: ns['_plan'](bad_plan, new_helper))
bad_plan = copy.deepcopy(old_plan); bad_plan['modules']['recovery']['sha256'] = '0' * 64
no('plan rejects different old active helper', lambda: ns['_plan'](bad_plan, new_helper))
bad_plan = copy.deepcopy(old_plan); del bad_plan['source_inputs'][next(iter(bad_plan['source_inputs']))]
no('plan rejects lost original source pin', lambda: ns['_plan'](bad_plan, new_helper))
for forbidden_path in [expected_targets['plan'], expected_targets['outer'], expected_targets['guard'], ns['FUTURE_COMBINED_ROOT'], ns['FUTURE_COMBINED_PEER'], fixed['helper']['path']]:
    bad_plan = copy.deepcopy(old_plan); bad_plan['source_inputs'].pop(next(iter(bad_plan['source_inputs']))); bad_plan['source_inputs'][forbidden_path] = '0' * 64
    no('plan rejects fresh-source collision or recursive authority ' + forbidden_path, lambda p=bad_plan: ns['_plan'](p, new_helper))
bad_plan = copy.deepcopy(old_plan); bad_plan['historical_representation']['source_clearance_context']['unexpected'] = good_descriptor
no('plan context closed seven-key domain', lambda: ns['_plan'](bad_plan, new_helper))
bad_plan = copy.deepcopy(old_plan); bad_plan['historical_representation']['source_clearance_context']['helper']['sha256'] = '0' * 64
no('plan old descriptive helper hash must agree', lambda: ns['_plan'](bad_plan, new_helper))
snapshot = copy.deepcopy(result)
def mutate_returned_containers(value):
    if type(value) is dict:
        for child in list(value.values()):
            mutate_returned_containers(child)
        value['independent_fictional_mutation_marker'] = True
    elif type(value) is list:
        for child in list(value):
            mutate_returned_containers(child)
        value.append('independent_fictional_mutation_marker')
mutate_returned_containers(result)
yes('mutating every returned mutable container leaves future build and fixed pins unchanged', ns['build'](metadata) == snapshot and fixed == {k: {'path': str(p), 'sha256': h} for k, (p, h) in expected_fixed.items()})
yes('guarded independent checks did not trigger forbidden audit events', forbidden_audit_events == [])
guard_active = False

for name, path in [('self', Path(__file__))]:
    with path.open('rb') as stream:
        raw = stream.read(16 * 2**20 + 1)
    assert len(raw) <= 16 * 2**20
    checked[str(path)] = sha(raw)
out = {
    'schema': 'promotion_v13_g7_coherent_route_independent_source_review_v1',
    'source_review_passed': True,
    'supersedes_unexecuted_peer_harness': str(I / 'review_builder.py'),
    'preserved_failed_peer_harness': {'path': str(I / 'review_builder02.py'), 'reason': 'The test assumed a fixed depth2000 JSON rejection that the source does not specify; the source has byte caps and native decoder recursion handling. No source change was needed.'},
    'draft01_returned_descriptor_alias': 'Parent found a mutable FIXED descriptor exposed by report. Selected draft02 copies that descriptor; independent recursive returned-container mutation check passes. Draft01 is not selected.',
    'blocking_findings': [],
    'builder': {'path': str(Q / 'build.draft02.py'), 'sha256': source_sha, 'bytes': len(source)},
    'held_files': {k: {'path': str(Q / 'held' / row[0]), 'sha256': row[1], 'bytes': row[2]} for k, row in held_spec.items()},
    'checked_files': dict(sorted(checked.items())),
    'checks': checks, 'check_count': len(checks),
    'fictional_negative_cases': rejections, 'negative_case_count': len(rejections),
    'source_input_conservation': {'original': 892, 'new': 898, 'all_original_pairs_retained': True, 'added_explicit_pins': added, 'checked_map_recursion': False},
    'context_note_correction': 'The active modules.recovery descriptor names future helper V14 with exact ce4 bytes. Descriptive source_clearance_context.helper instead names the held ce4 repair candidate actually cleared by root90fab. This corrects the ambiguous active-helper wording in the earlier context-requirements note; the held root does not clear future placement.',
    'future_output_paths_observed': False,
    'source_module_execution': 'Only the pure nine-buffer builder was executed. Helper, guard and outer sources were parsed/compared only. Assignment expressions were evaluated using only a Path constant and empty builtins.',
    'helper_context_scope': 'Fixed exact hashes authenticate finite provenance leaves; no nested checked map is recursively selected. The previously inspected readers enforce explicit source_inputs and current module/review identities.',
    'strictness_scope': 'Public build negatives retain immutable actual pins and reject corrupt buffers. Semantic helper negatives use in-memory copied documents only and grant no authority.',
    'side_effect_guard': {'forbidden_events': forbidden_audit_events, 'guarded_initial_build_calls': 2, 'guarded_build_after_recursive_result_mutation': True},
    'actual_target_writes': False, 'canonical_source_or_provider_or_runtime_executed': False,
    'future_combined_clearance_issued': False, 'execution_authorization': False,
    'runtime_admission': False, 'proof_credit': False, 'proof_acceptance': False, 'full_port_complete': False,
}
encoded = (json.dumps(out, sort_keys=True, indent=2) + '\n').encode()
with (I / 'review.json').open('xb') as stream:
    stream.write(encoded)
print(json.dumps({'report_sha256': sha(encoded), 'checks': len(checks), 'negative_cases': len(rejections), 'metadata_pins': len(checked), 'blocking_findings': [], 'actual_target_writes': False, 'full_port_complete': False}, sort_keys=True))
