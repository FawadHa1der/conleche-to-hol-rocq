"""Pure MAT9 staged-API tests with an explicitly fictional in-memory root.

No actual combined-root record, parameter resolution or MAT9 output is written.
"""
import ast
import builtins
import copy
import hashlib
import json
import os
from pathlib import Path
import subprocess

E = Path('/workspace/conleche-to-hol-rocq/verification/cloud/evidence')
O = E / 'persistent-string-promotion-v13-g7-mat9-retarget-source-v1'
SOURCE = O / 'build.draft03.py'
SOURCE_SHA = 'd8271cb63e1a20f29b04b53b0558b36f2f939c35affd4b7932e860c0aa529585'
checks, rejections, checked = [], [], {}

def sha(raw): return hashlib.sha256(raw).hexdigest()
def enc(value): return (json.dumps(value, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
def check(value, label):
    if not value: raise AssertionError(label)
    checks.append(label)
def read(path, expected):
    with path.open('rb') as stream: raw = stream.read(16 * 2**20 + 1)
    check(len(raw) <= 16 * 2**20 and sha(raw) == expected, 'bounded authenticated source/metadata ' + str(path))
    checked[str(path)] = {'sha256': expected, 'bytes': len(raw)}
    return raw

source = read(SOURCE, SOURCE_SHA)
tree = ast.parse(source)
check({n.names[0].name for n in tree.body if isinstance(n, ast.Import)} == {'ast', 'copy', 'datetime', 'hashlib', 'json', 'math', 're'}, 'pure finite imports')
check(not any(isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in {'open', 'exec', 'eval', 'compile', '__import__', 'input'} for n in ast.walk(tree)), 'builder has no I/O or code-execution call interface')
module = {'__name__': '_pure_mat9_source_builder', '__file__': str(SOURCE)}
exec(compile(source, str(SOURCE), 'exec'), module)
fixed = module['FIXED']
buffers = {ref['path']: read(Path(ref['path']), ref['sha256']) for ref in fixed.values()}
held_peer_path = E / 'persistent-string-promotion-v14-combined-peer-held-v1/combined-peer.held.json'
held_peer_raw = read(held_peer_path, '84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010')
held_peer = json.loads(held_peer_raw)
guard_path = E / 'persistent-string-promotion-v13-g7-coherent-route-source-v1/test-and-hold.py'
old_manifest = json.loads(read(E / 'persistent-string-promotion-v13-g7-coherent-route-source-v1/source-manifest.json', '5803c15bc18526f99442b7ba54871f6a96534feb63eb7dd5f0381eb5698754ae'))
guard_raw = read(guard_path, old_manifest['checked_files'][str(guard_path)])
nodes = [n for n in ast.parse(guard_raw).body if isinstance(n, ast.ClassDef) and n.name == 'Guarded']
check(len(nodes) == 1, 'only filesystem/process fixture guard extracted')
guard_scope = dict(builtins=builtins, os=os, Path=Path, subprocess=subprocess)
exec(compile(ast.Module(body=nodes, type_ignores=[]), '<fixtureguardonly>', 'exec'), guard_scope)

def reject(label, fn):
    try:
        with guard_scope['Guarded'](): fn()
    except (ValueError, KeyError) as exc:
        rejections.append({'case': label, 'exception': type(exc).__name__, 'message': str(exc)[:220]})
    else: raise AssertionError('negative passed: ' + label)

pending = module['pending_parameters']()
check(pending['source_root'] is None and pending['source_peer'] is None, 'actual combined root/peer remain null')
reject('pending parameters fail before metadata access', lambda: module['build']({}, pending))
changed_pending = module['pending_parameters'](); changed_pending['source_root'] = {'path': module['ROOT_PATH'], 'sha256': None}
reject('null hash fails closed', lambda: module['build']({}, changed_pending))
check(module['pending_parameters']() == pending, 'pending parameters independently allocated')

# The root below is a fictional in-memory parser fixture. It is never emitted.
# The peer bytes are real held evidence, mapped in memory to the proposed path;
# no test claims that this is a canonical placement or current root authority.
peer_ref = {'path': module['PEER_PATH'], 'sha256': sha(held_peer_raw)}
root_map = dict(held_peer['checked_files']); root_map[peer_ref['path']] = peer_ref['sha256']
fictional_root = {'schema': 'persistent_string_promotion_recovery_root_source_review_v13', 'issuer': 'root',
    'recorded_utc': held_peer['recorded_utc'], 'source_review_passed': True, 'blocking_findings': [],
    'checked_files': root_map, 'independent_source_review': peer_ref,
    'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}

def fixture(peer_mutate=None, root_mutate=None):
    peer = copy.deepcopy(held_peer)
    if peer_mutate is not None: peer_mutate(peer)
    peer_bytes = enc(peer)
    p = {'path': module['PEER_PATH'], 'sha256': sha(peer_bytes)}
    root = copy.deepcopy(fictional_root)
    root['independent_source_review'] = p
    root['checked_files'][p['path']] = p['sha256']
    if root_mutate is not None: root_mutate(root)
    root_bytes = enc(root)
    parameters = module['pending_parameters']()
    parameters['source_peer'] = p
    parameters['source_root'] = {'path': module['ROOT_PATH'], 'sha256': sha(root_bytes)}
    supplied = dict(buffers); supplied[module['PEER_PATH']] = peer_bytes; supplied[module['ROOT_PATH']] = root_bytes
    return supplied, parameters

supplied, parameters = fixture()
with guard_scope['Guarded']():
    result = module['build'](supplied, parameters)
    expected = copy.deepcopy(result)
    result['report']['source_root']['sha256'] = '0' * 64
    result['report']['offline_peer_provenance_descriptors']['repair_root_review']['sha256'] = '1' * 64
    result['report']['baseline'].clear(); result['files'].clear()
    result = module['build'](supplied, parameters)
check(result == expected, 'deterministic fixture build and returned-container mutation isolation')
check(set(result['files']) == {module['TARGET']}, 'one held byte buffer returned in fixture')
candidate = result['files'][module['TARGET']]
baseline = buffers[fixed['materializer']['path']]
old_tree, new_tree = ast.parse(baseline), ast.parse(candidate)
old_sources = ast.literal_eval(module['assignment'](old_tree, 'SOURCES').value)
new_sources = ast.literal_eval(module['assignment'](new_tree, 'SOURCES').value)
changed_roles = sorted(name for name in old_sources if old_sources[name] != new_sources[name])
check(changed_roles == sorted(module['ROLES']) and len(new_sources) == len(old_sources) == 27, 'only six of27 roles differ')
for role in old_sources.keys() - set(module['ROLES']): check(old_sources[role] == new_sources[role], 'retained role ' + role)
inverse = candidate
for role in module['ROLES']:
    for new, old in zip(new_sources[role], old_sources[role]):
        check(inverse.count(new.encode()) == 1, 'unique inverse descriptor occurrence ' + role)
        inverse = inverse.replace(new.encode(), old.encode())
check(inverse == baseline and len(candidate) == len(baseline) == 62250, 'inverse twelve-literal replacement restores entire62250B baseline')
for old, new in zip(old_tree.body, new_tree.body):
    if isinstance(old, ast.Assign) and len(old.targets) == 1 and isinstance(old.targets[0], ast.Name) and old.targets[0].id == 'SOURCES': continue
    check(ast.get_source_segment(baseline.decode(), old) == ast.get_source_segment(candidate.decode(), new), 'unchanged MAT statement ' + (getattr(old, 'name', None) or str(old.lineno)))
check(result['report']['root_runtime_checked_file_count'] == 901 and result['report']['peer_runtime_checked_file_count'] == 900, 'exact finite current map counts')
check(result['report']['actual_MAT9_placement'] is None and result['report']['MAT9_source_root_review'] is None and result['report']['MAT9_source_peer_review'] is None, 'future MAT authorities remain null even in fixture')

for role, ref in fixed.items():
    wrong = dict(supplied); wrong[ref['path']] = wrong[ref['path']] + b' '
    reject('fixed hash mismatch ' + role, lambda value=wrong: module['build'](value, parameters))
    missing = dict(supplied); missing.pop(ref['path'])
    reject('missing fixed metadata ' + role, lambda value=missing: module['build'](value, parameters))
for key in ('source_root', 'source_peer'):
    wrong = copy.deepcopy(parameters); wrong[key]['path'] = module['TARGET']
    reject('dependent output aliases current ' + key, lambda value=wrong: module['build'](supplied, value))
for field in ('execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete'):
    wrong = copy.deepcopy(parameters); wrong[field] = True
    reject('parameter authority ' + field, lambda value=wrong: module['build'](supplied, value))
for target in ('root', 'peer'):
    mutate_keyword = 'root_mutate' if target == 'root' else 'peer_mutate'
    for field in ('schema', 'source_review_passed', 'blocking_findings', 'execution_authorization', 'proof_acceptance', 'full_port_complete'):
        value = 'fictional' if field == 'schema' else False if field == 'source_review_passed' else ['fictional'] if field == 'blocking_findings' else True
        args = {mutate_keyword: lambda doc, field=field, value=value: doc.__setitem__(field, value)}
        bad_buffers, bad_params = fixture(**args)
        reject(target + ' altered ' + field, lambda b=bad_buffers, p=bad_params: module['build'](b, p))
    for bad_time in ('not-a-time', '2000-01-01T00:00:00+00:00', '2026-12-14T23:00:00+01:00', '2026-12-14T23:00:00'):
        args = {mutate_keyword: lambda doc, value=bad_time: doc.__setitem__('recorded_utc', value)}
        bad_buffers, bad_params = fixture(**args)
        reject(target + ' malformed/nonUTC/early timestamp ' + bad_time, lambda b=bad_buffers, p=bad_params: module['build'](b, p))
    args = {mutate_keyword: lambda doc: doc.__setitem__('extra', False)}
    bad_buffers, bad_params = fixture(**args)
    reject(target + ' extra field', lambda b=bad_buffers, p=bad_params: module['build'](b, p))
    for role in ('helper', 'plan', 'outer', 'guard'):
        args = {mutate_keyword: lambda doc, role=role: doc['checked_files'].pop(fixed[role]['path'])}
        bad_buffers, bad_params = fixture(**args)
        reject(target + ' omitted actual source ' + role, lambda b=bad_buffers, p=bad_params: module['build'](b, p))
    for path in (module['TARGET'], module['ROOT_PATH'], module['PROVENANCE']['repair_source_manifest']['path']):
        args = {mutate_keyword: lambda doc, path=path: doc['checked_files'].__setitem__(path, '0' * 64)}
        bad_buffers, bad_params = fixture(**args)
        reject(target + ' self/offline extra map edge ' + path, lambda b=bad_buffers, p=bad_params: module['build'](b, p))
for name in module['PROVENANCE']:
    bad_buffers, bad_params = fixture(peer_mutate=lambda doc, name=name: doc['offline_source_review_provenance'][name].__setitem__('sha256', '0' * 64))
    reject('peer offline provenance mismatch ' + name, lambda b=bad_buffers, p=bad_params: module['build'](b, p))
bad_buffers, bad_params = fixture(peer_mutate=lambda doc: doc['offline_source_review_provenance']['bounded_source_hash_inventory'].__setitem__('sha256', '0' * 64))
reject('observed inventory descriptor mismatch', lambda: module['build'](bad_buffers, bad_params))
for name, value in held_peer['scope'].items():
    if type(value) is bool:
        bad_buffers, bad_params = fixture(peer_mutate=lambda doc, name=name, value=value: doc['scope'].__setitem__(name, not value))
        reject('peer scope flag ' + name, lambda b=bad_buffers, p=bad_params: module['build'](b, p))
for raw in (b'{"x":1,"x":2}', b'{"x":NaN}', b'{"x":Infinity}', b'{"x":1e999}', b'[]', b'\xff'):
    reject('strict JSON ' + repr(raw), lambda raw=raw: module['strict'](raw))

report = {'schema': 'promotion_v13_g7_mat9_staged_source_regression_v1',
    'selected_builder': {'path': str(SOURCE), 'sha256': SOURCE_SHA},
    'check_count': len(checks), 'checks': checks, 'rejection_count': len(rejections), 'rejections': rejections,
    'checked_source_and_metadata': checked, 'pending_parameters': pending,
    'positive_root_record_was_fictional_in_memory_only': True,
    'held_peer_was_not_claimed_canonically_placed': True,
    'fixture_output_buffer_bytes': len(candidate), 'fixture_output_source_written': False,
    'actual_source_root_descriptor': None, 'actual_source_peer_descriptor': None,
    'actual_MAT9_output_descriptor': None,
    'all_six_descriptor_and_other_byte_conservation_checks_passed': True,
    'materializer_function_or_provider_or_runtime_executed': False,
    'execution_authorization': False, 'runtime_admission': False, 'proof_acceptance': False, 'full_port_complete': False}
raw = enc(report)
with (O / 'regression.json').open('xb') as stream: stream.write(raw)
with (O / 'parameters.pending.json').open('xb') as stream: stream.write(enc(pending))
print(json.dumps({'checks': len(checks), 'rejections': len(rejections), 'metadata_count': len(checked), 'regression_sha256': sha(raw), 'fixture_source_bytes_not_written': len(candidate), 'actual_root_peer_and_MAT9_output_remain_null': True, 'full_port_complete': False}, sort_keys=True))
