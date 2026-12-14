#!/usr/bin/env python3
"""Read explicit source metadata; invoke frozen pure API; save held static3 only."""
import hashlib
import json
from pathlib import Path

R = Path('/workspace/conleche-to-hol-rocq')
C = R/'verification/cloud'
E = C/'evidence'
O = E/'persistent-string-promotion-v13-d12-selection-resolved-source-v1'
B = E/'persistent-string-promotion-v13-d12-selection-builder-source-v1'
ISSUANCE = E/'persistent-string-promotion-boundary-builder-root-source-v9'
PINNED = {
    'builder': (B/'build.draft03.py', '8a97a5b659f93da7fdaa010b6fce76c7ed5afed2c15dcbefd840c4ee3b265dfb'),
    'builder_manifest': (B/'manifest.json', 'b8d6edde1efea3093336753438c0847f0bd469aab9b0a5cd2b7dd8152b6bdf3f'),
    'builder_freeze': (B/'freeze.json', '2eec29941d1301df66e9deb8925b4ee3f233ddb5403958f48825a1d26d75381a'),
    'builder_peer': (B/'independent-v1/final-review-v1.json', 'fe9e2ef2bc4c83c7cb8d07f6a273b02ea5e426a21461b924ec21fae0620ccc99'),
    'builder_API': (B/'api-contract-v2.json', 'eaa8de9f6f71f70bf75c75fbb2ae56f49182501649d9e779c562ee40bb58c743'),
    'MAT9_issuance': (ISSUANCE/'generation.json', '9c57028af34ec53a075a14f91935959d52daec64913c761d50f4a8c124068500'),
    'MAT9_issuance_return': (ISSUANCE/'issuance-tool-return.json', 'eaabfc90fde4627c88120894e37cb4bf5eb9db75d84e1151babfede361475533'),
    'MAT9_peer': (C/'persistent-string-promotion-boundary-builder-independent-source-review-v9.json', '87f814af40d7cfe94dc81173d97bccdc24c813fa3b1c80ede6dc0563f0415149'),
    'MAT9_root': (C/'persistent-string-promotion-boundary-builder-root-source-review-v9.json', 'ad3dc387a9e1be4544c11e86cf0f50ef6f940cdf323eb10ce132c010c8e67400'),
}
buffers = {}
checked = {}

def read(ref):
    p, h = ref['path'], ref['sha256']
    raw = Path(p).read_bytes()
    assert hashlib.sha256(raw).hexdigest() == h, p
    assert p not in buffers or buffers[p] == raw
    buffers[p] = raw
    checked[p] = {'sha256': h, 'bytes': len(raw)}
    return raw

def descriptor(path, raw):
    return {'path': str(path), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}

def emit(name, raw):
    with (O/name).open('xb') as out:
        out.write(raw)
    return descriptor(O/name, raw)

def encoded(obj):
    return (json.dumps(obj, sort_keys=True, indent=2, allow_nan=False)+'\n').encode()

def main():
    docs = {}
    for role, (p, h) in PINNED.items():
        raw = read({'path': str(p), 'sha256': h})
        if role != 'builder':
            docs[role] = json.loads(raw)
    manifest, freeze, peer = docs['builder_manifest'], docs['builder_freeze'], docs['builder_peer']
    assert freeze['manifest']['sha256'] == PINNED['builder_manifest'][1]
    assert freeze['source_API_review_passed'] is True and peer['source_review_passed'] is True and peer['blocking_findings'] == []
    assert manifest['selected_source']['sha256'] == PINNED['builder'][1]
    assert manifest['selected_peer']['sha256'] == PINNED['builder_peer'][1]
    pending_ref = docs['builder_API']['selected_pending_parameters']
    params = json.loads(read({'path': pending_ref['path'], 'sha256': pending_ref['sha256']}))
    assert all(params[k] is None for k in ('materializer_root', 'materializer_peer', 'materializer_root_map_count', 'materializer_peer_map_count', 'planner_source_root', 'planner_source_peer'))
    issuance = docs['MAT9_issuance']
    assert issuance['issuer'] == 'root' and issuance['source_review_passed'] is True and issuance['blocking_findings'] == []
    assert issuance['canonical_source_reviews_issued'] is True
    assert docs['MAT9_issuance_return']['result']['exit_code'] == 0
    assert docs['MAT9_issuance_return']['result']['chunk_id'] == 'd5e000'
    assert all(issuance[k] is False for k in ('execution_authorization', 'runtime_admission', 'proof_acceptance', 'full_port_complete', 'materializer_or_provider_executed', 'selected_payload_capture_or_stat_performed', 'new_complete_selection_generated', 'final_U_K_R_fit_established'))
    for role, key, count in [('materializer_peer', 'MAT9_peer', 28), ('materializer_root', 'MAT9_root', 29)]:
        p, h = PINNED[key]
        ref = {'path': str(p), 'sha256': h}
        params[role] = ref
        params[role + '_map_count'] = count
        canonical = issuance['canonical_peer' if role.endswith('_peer') else 'canonical_root']
        assert canonical['path'] == ref['path'] and canonical['sha256'] == ref['sha256']
        assert len(docs[key]['checked_files']) == count
    scope = {'__name__': 'held_D12_actual_source_composition'}
    source = buffers[str(PINNED['builder'][0])]
    exec(compile(source, str(PINNED['builder'][0]), 'exec'), scope)
    for value in scope['FIXED'].values():
        read(value)
    read(scope['PATH_CHOICE'])
    for value in scope['ACTIVE'].values():
        read(value)
    old = json.loads(buffers[scope['FIXED']['old_template']['path']])
    resolved = json.loads(buffers[scope['FIXED']['old_resolved']['path']])
    for role in ('base_projection', 'policy'):
        read(old['known_source_anchors'][role])
    for row in old['explicit_source_map_closures']:
        read(row['descriptor'])
    for role in scope['REVIEW_SLOTS']:
        read(resolved['pending_pre_selection_descriptors'][role])
    result = scope['static_packet'](params, buffers)
    assert len(result['held_files']) == 3 and result['audit']['retained_old_pair_count'] == 15721
    assert result['audit']['known_anchor_count'] == 48 and result['audit']['shallow_map_count'] == 16 and result['audit']['pending_descriptor_count'] == 6
    assert params['planner_source_root'] is params['planner_source_peer'] is None
    assert all(result['audit'][k] is False for k in ('old_declaration_selected', 'canonical_outputs_written', 'payload_read_or_stat', 'runtime_admission', 'proof_acceptance', 'full_port_complete'))
    names = {'proposal': 'paths.held.json', 'template': 'configuration.pending.held.json', 'planner': 'planner.held.py'}
    held = {}
    for role, name in names.items():
        target = result['descriptors'][role]
        raw = result['held_files'][target['path']]
        assert hashlib.sha256(raw).hexdigest() == target['sha256']
        held[role] = emit(name, raw)
    params_ref = emit('parameters.actual-static-driver-pending.json', encoded(params))
    report = {
        'schema': 'promotion_v13_D12_actual_MAT_parameters_held_static_generation_v1',
        'source_composition_passed': True, 'blocking_findings': [],
        'builder_source': descriptor(PINNED['builder'][0], source),
        'actual_parameters': params_ref, 'actual_held_files': held,
        'future_canonical_descriptors_not_placed_here': result['descriptors'],
        'pure_API_audit': result['audit'], 'checked_source_metadata': dict(sorted(checked.items())),
        'metadata_file_count': len(checked), 'metadata_bytes': sum(v['bytes'] for v in checked.values()),
        'canonical_outputs_written': False, 'generated_planner_driver_or_MAT_executed': False,
        'selected_payload_read_or_stat_performed': False, 'current_absence_or_resource_observed': False,
        'driver_source_review_parameters': None, 'driver_bytes_emitted': False,
        'actual_final_SC_count': None, 'actual_final_SC_bytes': None, 'actual_H_Q_or_sessions': None,
        'complete_final_U_K_R_fit_established': False, 'runtime_admission': False,
        'execution_authorization': False, 'proof_acceptance': False, 'full_port_complete': False,
    }
    report_ref = emit('generation.json', encoded(report))
    print(json.dumps({'generation': report_ref, 'actual_held_files': held, 'future_canonical_descriptors_not_placed_here': result['descriptors'], 'static_carrier_count_not_final_SC': result['audit']['static_carrier_count_not_final_SC'], 'metadata_file_count': len(checked), 'metadata_bytes': report['metadata_bytes'], 'driver_parameters_pending': True}, sort_keys=True))

if __name__ == '__main__':
    main()
