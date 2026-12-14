"""Bounded metadata fixtures for the pure held-route builder; never run outputs."""
import ast
import builtins
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess

O = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-g7-coherent-route-source-v1')
SOURCE = O / 'build.draft01.py'
EXPECTED = 'ae5348ce815ac0c26ea77c87e0ec5f2701eba2aa140cc03daaa2b4dd2bd2a5c2'
checks, rejected, reads = [], [], {}


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def check(ok, name):
    if not ok:
        raise AssertionError(name)
    checks.append(name)


def read(path, expected):
    with Path(path).open('rb') as stream:
        raw = stream.read(16 * 2**20 + 1)
    check(len(raw) <= 16 * 2**20 and sha(raw) == expected, 'bounded authenticated source/metadata ' + str(path))
    reads[str(path)] = {'sha256': expected, 'bytes': len(raw)}
    return raw


source = read(SOURCE, EXPECTED)
tree = ast.parse(source)
imports = {node.names[0].name for node in tree.body if isinstance(node, ast.Import)}
check(imports == {'ast', 'copy', 'hashlib', 'json', 'math', 're'}, 'pure builder import allowlist')
check(not any(isinstance(node, ast.ImportFrom) for node in ast.walk(tree)), 'no hidden from-import interface')
check(not any(isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id in {'open', 'eval', 'exec', '__import__', 'compile', 'input'} for node in ast.walk(tree)), 'builder contains no filesystem, dynamic execution or input calls')
namespace = {'__name__': '_held_route_pure_builder', '__file__': str(SOURCE)}
exec(compile(source, str(SOURCE), 'exec'), namespace)
fixed, targets = namespace['FIXED'], namespace['TARGETS']
buffers = {ref['path']: read(ref['path'], ref['sha256']) for ref in fixed.values()}
saved_buffers = dict(buffers)


class Guarded:
    def __enter__(self):
        self.saved = []
        def forbidden(*args, **kwargs):
            raise AssertionError('pure builder attempted filesystem/process/provider work')
        for owner, names in ((builtins, ('open', 'input')),
                             (os, ('open', 'stat', 'lstat', 'listdir', 'scandir', 'system', 'fork', 'posix_spawn', 'posix_spawnp')),
                             (subprocess, ('Popen', 'run', 'call', 'check_call', 'check_output')),
                             (Path, ('open', 'read_bytes', 'read_text', 'write_bytes', 'write_text', 'stat', 'lstat', 'iterdir', 'mkdir', 'unlink', 'rename', 'replace'))):
            for name in names:
                if hasattr(owner, name):
                    self.saved.append((owner, name, getattr(owner, name)))
                    setattr(owner, name, forbidden)
        return self
    def __exit__(self, *args):
        for owner, name, value in reversed(self.saved):
            setattr(owner, name, value)


with Guarded():
    first = namespace['build'](buffers)
    second = namespace['build'](buffers)
check(first == second, 'two guarded builds are deterministic')
check(buffers == saved_buffers, 'builder leaves supplied buffers unchanged')
check(type(first) is dict and set(first) == {'files', 'report'}, 'closed held result')
files, report = first['files'], first['report']
check(set(files) == set(targets.values()) and len(files) == 4 and all(type(raw) is bytes for raw in files.values()), 'exact four returned byte buffers')
check(files[targets['helper']] == buffers[fixed['helper']['path']] and sha(files[targets['helper']]) == 'ce4f8d19603a8aebec602285b1224641dd70be29910693455839c80b878005bd', 'helper output exact reviewed candidate')
old_plan = json.loads(buffers[fixed['old_plan']['path']])
new_plan = json.loads(files[targets['plan']])
changed = sorted(key for key in old_plan if old_plan[key] != new_plan[key])
check(set(old_plan) == set(new_plan) and changed == ['historical_representation', 'modules', 'source_inputs', 'source_root_review_path'], 'exact four changed plan fields')
for key in old_plan.keys() - set(changed):
    check(old_plan[key] == new_plan[key], 'unchanged plan field ' + key)
check(new_plan['schema'] == old_plan['schema'] == 'persistent_string_promotion_recovery_source_plan_v13', 'V13 plan schema preserved')
check(new_plan['source_root_review_schema'] == 'persistent_string_promotion_recovery_root_source_review_v13', 'V13 combined-review schema preserved')
check(len(new_plan['actual_anchors']) == 18 and all(value is None for value in new_plan['actual_anchors'].values()), 'all18 actual anchors remain pending')
check(len(old_plan['source_inputs']) == 892 and len(new_plan['source_inputs']) == 898 and all(new_plan['source_inputs'].get(path) == sha for path, sha in old_plan['source_inputs'].items()), 'all892 exact original source pins retained')
addition = {path: sha for path, sha in new_plan['source_inputs'].items() if path not in old_plan['source_inputs']}
check(addition == report['added_explicit_source_pins'] and len(addition) == 6, 'exact six new explicit provenance/source leaves')
check(not set(new_plan['source_inputs']) & {targets['plan'], targets['outer'], targets['guard'], namespace['FUTURE_COMBINED_ROOT'], namespace['FUTURE_COMBINED_PEER']}, 'plan source map excludes dependent outputs and future reviews')
old_context = old_plan['historical_representation']['source_clearance_context']
new_context = new_plan['historical_representation']['source_clearance_context']
check(set(old_context) == set(new_context) and all(new_context[key] == fixed[key] for key in namespace['CONTEXT_HELPER_KEYS']), 'exact four current held-helper context descriptors')
check(all(new_context[key] == old_context[key] for key in namespace['CONTEXT_PROVIDER_KEYS']), 'all three provider provenance slots unchanged')
expected_representation = copy.deepcopy(old_plan['historical_representation'])
expected_representation['source_clearance_context'] = new_context
check(new_plan['historical_representation'] == expected_representation, 'all policy, limits and representation obligations unchanged')
check(report['actual_target_placement_record'] is None and report['canonical_helper_source_clearance'] is None and report['future_materializer_source_and_reviews'] is None, 'future placement/canonical/MAT authorities absent')
check(report['future_combined_root']['sha256'] is None and report['future_combined_peer']['sha256'] is None, 'future combined root/peer hashes null')


def assignment(raw, name):
    result = [node for node in ast.parse(raw).body if isinstance(node, ast.Assign) and len(node.targets) == 1 and isinstance(node.targets[0], ast.Name) and node.targets[0].id == name]
    check(len(result) == 1, 'unique assignment ' + name)
    return result[0]


for role, changed_names in (('outer', {'V7_PLAN', 'V7_PLAN_SHA'}), ('guard', {'V7_PLAN', 'V7_PLAN_SHA', 'V7_OUTER', 'V7_OUTER_SHA', 'V7_REVIEW', 'V7_MODULES'})):
    old = buffers[fixed['old_' + role]['path']].decode('ascii')
    new = files[targets[role]].decode('ascii')
    old_tree, new_tree = ast.parse(old), ast.parse(new)
    check(len(old_tree.body) == len(new_tree.body), role + ' top-level statement count preserved')
    for old_node, new_node in zip(old_tree.body, new_tree.body):
        name = old_node.targets[0].id if isinstance(old_node, ast.Assign) and len(old_node.targets) == 1 and isinstance(old_node.targets[0], ast.Name) else None
        if name in changed_names:
            continue
        check(ast.get_source_segment(old, old_node) == ast.get_source_segment(new, new_node), role + ' unchanged top-level source ' + (getattr(old_node, 'name', None) or str(old_node.lineno)))
    check(ast.literal_eval(assignment(new, 'V7_PLAN_SHA').value) == sha(files[targets['plan']]), role + ' pins exact held plan bytes')
    check(ast.dump(assignment(new, 'V7_PLAN').value, include_attributes=False) == ast.dump(ast.parse("CLOUD/'persistent-string-promotion-launcher-candidate-v14.json'", mode='eval').body, include_attributes=False), role + ' pins exact future plan path')
check(ast.literal_eval(assignment(files[targets['guard']], 'V7_OUTER_SHA').value) == sha(files[targets['outer']]), 'guard pins exact held outer bytes')
check(ast.literal_eval(assignment(files[targets['guard']], 'V7_MODULES').value) == new_plan['modules'], 'guard modules exactly match held plan')


def reject(label, fn):
    try:
        with Guarded():
            fn()
    except (ValueError, KeyError, SyntaxError) as exc:
        rejected.append({'case': label, 'exception': type(exc).__name__, 'message': str(exc)[:240]})
    else:
        raise AssertionError('negative fixture passed: ' + label)


for role, ref in fixed.items():
    missing = dict(buffers); missing.pop(ref['path'])
    reject('missing fixed metadata ' + role, lambda value=missing: namespace['build'](value))
    wrong = dict(buffers); wrong[ref['path']] = wrong[ref['path']] + b' '
    reject('wrong fixed metadata hash ' + role, lambda value=wrong: namespace['build'](value))
    typed = dict(buffers); typed[ref['path']] = bytearray(typed[ref['path']])
    reject('nonimmutable metadata ' + role, lambda value=typed: namespace['build'](value))
foreign = dict(buffers); foreign['/tmp/fictional-unselected-source'] = b''
reject('foreign extra metadata', lambda: namespace['build'](foreign))
for raw in (b'{"x":1,"x":2}', b'{"x":NaN}', b'{"x":Infinity}', b'{"x":-Infinity}', b'{"x":1e999}', b'[]', b'null', b'{', b'\xff'):
    reject('strict JSON rejects ' + repr(raw), lambda raw=raw: namespace['strict_json'](raw))
docs = {name: json.loads(buffers[fixed[name]['path']]) for name in ('helper_manifest', 'helper_freeze', 'helper_peer', 'held_helper_root')}
for name in docs:
    for flag in ('execution_authorization', 'proof_acceptance', 'full_port_complete'):
        mutated = copy.deepcopy(docs); mutated[name][flag] = True
        reject(name + ' forbids ' + flag, lambda value=mutated: namespace['_validate_helper_context'](value))
for name, field, value in (
        ('helper_manifest', 'source_only', False), ('helper_freeze', 'source_only', False),
        ('helper_peer', 'candidate_source_review_passed', False), ('helper_peer', 'blocking_findings', ['fictional']),
        ('helper_peer', 'runtime_admission', True), ('helper_peer', 'actual_target_writes', True),
        ('held_helper_root', 'issuer', 'peer'), ('held_helper_root', 'source_review_passed', False),
        ('held_helper_root', 'runtime_admission', True), ('held_helper_root', 'combined_runtime_source_clearance_reissued', True),
        ('held_helper_root', 'dependent_source_pins_retargeted', True), ('held_helper_root', 'canonical_source_modified', True)):
    mutated = copy.deepcopy(docs); mutated[name][field] = value
    reject(name + ' rejects altered ' + field, lambda value=mutated: namespace['_validate_helper_context'](value))
for name, field in (('helper_manifest', 'candidate'), ('helper_manifest', 'source'), ('helper_freeze', 'candidate'), ('helper_freeze', 'source_manifest'), ('helper_peer', 'candidate'), ('held_helper_root', 'held_candidate'), ('held_helper_root', 'source'), ('held_helper_root', 'independent_review')):
    mutated = copy.deepcopy(docs); mutated[name][field]['sha256'] = '0' * 64
    reject(name + ' rejects descriptor mismatch ' + field, lambda value=mutated: namespace['_validate_helper_context'](value))
for name in ('helper_manifest', 'helper_peer', 'held_helper_root'):
    for refname in ('helper', 'old_helper'):
        mutated = copy.deepcopy(docs); mutated[name]['checked_files'].pop(fixed[refname]['path'])
        reject(name + ' omits ' + refname, lambda value=mutated: namespace['_validate_helper_context'](value))
helper_ref = {'path': targets['helper'], 'sha256': fixed['helper']['sha256']}
for flag in ('ready', 'execution_authorization', 'compiler_launch_authorized', 'proof_acceptance', 'full_port_complete'):
    mutated = copy.deepcopy(old_plan); mutated[flag] = True
    reject('plan forbids ' + flag, lambda value=mutated: namespace['_plan'](value, helper_ref))
mutated = copy.deepcopy(old_plan); mutated['actual_anchors'][next(iter(mutated['actual_anchors']))] = False
reject('plan actual anchors cannot become false instead of null', lambda: namespace['_plan'](mutated, helper_ref))
for path in (targets['plan'], targets['outer'], targets['guard'], namespace['FUTURE_COMBINED_ROOT'], namespace['FUTURE_COMBINED_PEER']):
    mutated = copy.deepcopy(old_plan)
    mutated['source_inputs'].pop(next(iter(mutated['source_inputs'])))
    mutated['source_inputs'][path] = '0' * 64
    reject('same-count rehashed dependent map edge ' + path, lambda value=mutated: namespace['_plan'](value, helper_ref))
reject('operational helper aliases plan output', lambda: namespace['_plan'](old_plan, {'path': targets['plan'], 'sha256': fixed['helper']['sha256']}))
reject('operational helper aliases existing historical input', lambda: namespace['_plan'](old_plan, fixed['old_helper']))
for path in ('/tmp/foreign.py', namespace['C'] + '/x/../y.py', namespace['C'] + '//x.py', namespace['C'] + '/x\x00.py'):
    reject('noncanonical/foreign descriptor ' + repr(path), lambda path=path: namespace['descriptor']({'path': path, 'sha256': '0' * 64}))
reject('duplicate target assignment rejected', lambda: namespace['_replace_rhs'](b'X=1\nX=2\n', {'X': '3'}))
reject('missing target assignment rejected', lambda: namespace['_replace_rhs'](b'Y=1\n', {'X': '3'}))
reject('invalid assignment RHS rejected', lambda: namespace['_replace_rhs'](b'X=1\n', {'X': '('}))
check(len(rejected) >= 90, 'meaningful strictness, monotonicity, authority and cycle negative coverage')

held = O / 'held'
held.mkdir()
allowlist, held_descriptors = [], {}
for role, target in targets.items():
    name = {'helper': 'recovery_operational_v14.py', 'plan': 'plan-v14.json', 'outer': 'outer-v14.py', 'guard': 'guard-v14.py'}[role]
    path = held / name
    with path.open('xb') as stream:
        stream.write(files[target])
    allowlist.append(str(path))
    held_descriptors[role] = {'path': str(path), 'sha256': sha(files[target]), 'bytes': len(files[target]), 'proposed_target_path': target}
result = {
    'schema': 'promotion_v13_g7_coherent_held_route_author_regression_v1',
    'builder': {'path': str(SOURCE), 'sha256': EXPECTED},
    'check_count': len(checks), 'checks': checks, 'rejection_count': len(rejected), 'rejections': rejected,
    'checked_source_and_metadata': reads, 'held_outputs': held_descriptors,
    'held_output_allowlist': allowlist, 'derivation': report,
    'filesystem_process_guards_used_during_build': True,
    'generated_source_executed': False, 'actual_target_placement_performed': False,
    'source_only': True, 'execution_authorization': False, 'runtime_admission': False,
    'proof_acceptance': False, 'full_port_complete': False,
}
data = (json.dumps(result, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
with (O / 'regression.json').open('xb') as stream:
    stream.write(data)
print(json.dumps({'checks': len(checks), 'rejections': len(rejected), 'metadata_count': len(reads), 'metadata_bytes': sum(row['bytes'] for row in reads.values()), 'held_outputs': held_descriptors, 'regression_sha256': sha(data), 'full_port_complete': False}, sort_keys=True))
