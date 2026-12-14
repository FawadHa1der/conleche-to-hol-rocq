"""Explicit in-memory source composition tests; no fixture authorities saved."""
import ast
import copy
import hashlib
import json
from pathlib import Path

O = Path(__file__).resolve().parent
SOURCE = O/'build.draft03.py'
EXPECTED = '8a97a5b659f93da7fdaa010b6fce76c7ed5afed2c15dcbefd840c4ee3b265dfb'
raw = SOURCE.read_bytes()
assert hashlib.sha256(raw).hexdigest() == EXPECTED
scope = {'__name__': 'source_only_D12_fixture_test'}
exec(compile(raw, str(SOURCE), 'exec'), scope)
checked = {str(SOURCE): EXPECTED}
buffers = {}
checks = []

def check(value, label):
    assert value, label
    checks.append(label)

def read(ref):
    p, h = ref['path'], ref['sha256']
    b = Path(p).read_bytes()
    check(hashlib.sha256(b).hexdigest() == h, 'metadata pin ' + p)
    assert p not in buffers or buffers[p] == b
    buffers[p] = b
    checked[p] = h
    return b

def rejected(call, label):
    try:
        call()
    except (ValueError, TypeError, KeyError, json.JSONDecodeError):
        checks.append(label)
    else:
        raise AssertionError(label)

def fixture_record(p, obj):
    # These bytes and descriptors never leave memory or become saved authority.
    b = scope['encode'](obj)
    buffers[p] = b
    return scope['ref'](p, b)

for ref in scope['FIXED'].values():
    read(ref)
read(scope['PATH_CHOICE'])
for ref in scope['ACTIVE'].values():
    read(ref)
old = json.loads(buffers[scope['FIXED']['old_template']['path']])
resolved = json.loads(buffers[scope['FIXED']['old_resolved']['path']])
for role in ('base_projection', 'policy'):
    read(old['known_source_anchors'][role])
for row in old['explicit_source_map_closures']:
    read(row['descriptor'])
for role in scope['REVIEW_SLOTS']:
    read(resolved['pending_pre_selection_descriptors'][role])
params_raw = (O/'parameters.pending-v2.json').read_bytes()
checked[str(O/'parameters.pending-v2.json')] = hashlib.sha256(params_raw).hexdigest()
pending = json.loads(params_raw)
rejected(lambda: scope['static_packet'](pending, buffers), 'NULL MAT reviews fail closed')
params = copy.deepcopy(pending)
source = scope['ACTIVE']['materializer']
sources = scope['assignment_value'](buffers[source['path']], 'SOURCES')
matmap = {source['path']: source['sha256'], **{p: h for p, h in sources.values()}}
common = {'source_review_passed': True, 'blocking_findings': [], 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
peer = fixture_record(scope['C']+'/D12-test-memory-only-MAT-peer.json', {**common, 'issuer': 'fixture-only', 'checked_files': matmap})
root = fixture_record(scope['C']+'/D12-test-memory-only-MAT-root.json', {**common, 'issuer': 'root', 'independent_source_review': peer, 'checked_files': {**matmap, peer['path']: peer['sha256']}})
params.update(materializer_root=root, materializer_peer=peer, materializer_root_map_count=29, materializer_peer_map_count=28)
result = scope['static_packet'](params, buffers)
check(set(result['held_files']) == {scope['DESTINATIONS'][k] for k in ('proposal', 'template', 'planner')}, 'exact three held outputs')
configuration = scope['decode'](result['held_files'][scope['DESTINATIONS']['template']])
check(len(configuration['known_source_anchors']) == 48 and len(configuration['explicit_source_map_closures']) == 16 and all(v is None for v in configuration['pending_pre_selection_descriptors'].values()), 'exact48/16/6 withNULL')
check(result['audit']['retained_old_pair_count'] == 15721 and result['audit']['old_declaration_selected'] is False, 'offline15721 subset comparator')
check(result['audit']['actual_final_SC_count'] is result['audit']['actual_final_SC_bytes'] is None, 'no actualSC count orbytes')
old_declaration_path = scope['FIXED']['old_declaration']['path']
check(old_declaration_path not in [x['path'] for x in configuration['known_source_anchors'].values()], 'offline declaration not an anchor')
for role in scope['ACTIVE_ROLES']:
    check(configuration['known_source_anchors']['retained_D11_'+role] == old['known_source_anchors'][role], 'retained alias '+role)
for before, after in zip(old['explicit_source_map_closures'], configuration['explicit_source_map_closures'][:10]):
    expect = copy.deepcopy(before)
    if expect['role'] in scope['MAP_ROLES']:
        expect['role'] = 'retained_D11_' + expect['role']
    check(after == expect, 'old row conserved '+before['role'])
for p, b in result['held_files'].items():
    buffers[p] = b
required = {v['path']: v['sha256'] for v in result['descriptors'].values()}
plannerpeer = fixture_record(scope['C']+'/D12-test-memory-only-planner-peer.json', {**common, 'checked_files': required})
plannerroot = fixture_record(scope['C']+'/D12-test-memory-only-planner-root.json', {**common, 'issuer': 'root', 'checked_files': {**required, plannerpeer['path']: plannerpeer['sha256']}, 'independent_source_review': plannerpeer})
params.update(planner_source_peer=plannerpeer, planner_source_root=plannerroot)
driver = scope['driver_packet'](params, buffers)
check(len(driver['held_files']) == 1 and driver['audit']['all_other_driver_bytes_conserved'] is True, 'driver exact three assignment delta')
check(driver['audit']['actual_source_stat_census_performed'] is False, 'driver never executed')
mutated = copy.deepcopy(params);mutated['materializer_peer_map_count'] = True
rejected(lambda: scope['static_packet'](mutated, buffers), 'bool map count rejected')
mutated = copy.deepcopy(params);mutated['materializer_root_map_count'] += 1
rejected(lambda: scope['static_packet'](mutated, buffers), 'wrong MAT count rejected')
mutated = dict(buffers);mutated[source['path']] += b'\n'
rejected(lambda: scope['static_packet'](params, mutated), 'source SHA mismatch rejected')
mutated = copy.deepcopy(params);mutated['full_port_complete'] = 0
rejected(lambda: scope['static_packet'](mutated, buffers), 'typed false authority required')
rejected(lambda: scope['decode'](b'{"a":1,"a":2}'), 'duplicate JSON keys rejected')
rejected(lambda: scope['decode'](b'{"a":NaN}'), 'NaN rejected')
rejected(lambda: scope['descriptor']({'path': scope['C']+'/../bad', 'sha256': '0'*64}), 'parent traversal rejected')
check(all(scope['clearance'](json.loads(buffers[scope['ACTIVE'][role]['path']])) for role in ('combined_source_root', 'combined_source_peer')), 'actual900/901 maps accepted including external native sources')
for p in [scope['DESTINATIONS']['driver'], scope['DESTINATIONS']['planner'], scope['DESTINATIONS']['template'], scope['DESTINATIONS']['proposal'], scope['D']+'/source-resolution-observation-v1/provenance.json']:
    bad = copy.deepcopy(params);bad['planner_source_peer'] = fixture_record(p, {**common, 'checked_files': required})
    rejected(lambda: scope['driver_packet'](bad, buffers), 'review output collision rejected ' + p)
    if p in result['held_files']: buffers[p] = result['held_files'][p]
    else: buffers.pop(p, None)
report = {'schema': 'promotion_v13_D12_builder_in_memory_source_tests_v1', 'source': {'path': str(SOURCE), 'sha256': EXPECTED}, 'source_tests_passed': True, 'checked_source_metadata': checked, 'check_count': len(checks), 'checks': checks, 'fixture_authority_records_saved': False, 'fixture_derived_runtime_outputs_saved': False, 'generated_planner_or_driver_executed': False, 'canonical_outputs_written': False, 'payload_read_or_stat': False, 'runtime_admission': False, 'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False}
with (O/'source-tests-v2.json').open('x') as out:
    out.write(json.dumps(report, sort_keys=True, indent=2)+'\n')
print(json.dumps({'source_tests_passed': True, 'checks': len(checks), 'source_metadata_pins': len(checked), 'report_sha256': hashlib.sha256((O/'source-tests-v2.json').read_bytes()).hexdigest(), 'fixture_records_or_outputs_saved': False}))
