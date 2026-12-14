"""Authenticate finite canonical source placement; emit held three-source peer only."""
from pathlib import Path
from datetime import datetime
import ast
import hashlib
import json

R = Path('/workspace/conleche-to-hol-rocq')
C = R / 'verification/cloud'
E = C / 'evidence'
O = E / 'persistent-string-promotion-v13-d12-static-concrete-independent-v1'
H = E / 'persistent-string-promotion-v13-d12-selection-resolved-source-v1'
G = E / 'persistent-string-promotion-v13-d12-static-root-v1'
D = E / 'persistent-string-promotion-boundary-selection-v12-draft'
checks = []
checked = {}
buffers = {}

def require(value, label):
    assert value, label
    checks.append(label)

def read(path, sha256, size=None):
    path = str(path)
    raw = Path(path).read_bytes()
    require(hashlib.sha256(raw).hexdigest() == sha256, 'SHA256: ' + path)
    if size is not None:
        require(len(raw) == size, 'bytes: ' + path)
    checked[path] = {'sha256': sha256, 'bytes': len(raw)}
    buffers[path] = raw
    return raw

def load(path, sha256, size=None):
    return json.loads(read(path, sha256, size))

def ref(path):
    return {'path': str(path), 'sha256': checked[str(path)]['sha256']}

def emit(name, value):
    raw = (json.dumps(value, ensure_ascii=True, sort_keys=True, indent=2, allow_nan=False) + '\n').encode()
    path = O / name
    with path.open('xb') as output:
        output.write(raw)
    return {'path': str(path), 'sha256': hashlib.sha256(raw).hexdigest(), 'bytes': len(raw)}

def main():
    generation = load(G/'generation.json', 'e48f1c9d83d1a78e6fdddc2ac05071f56d60c3365bfe877caaa4cec6885eda3f', 13253)
    receipt = load(G/'placement-tool-return.json', '860d13e86f781e9de3408822cc3de9e0f109e23daea66b7294bd0afb6220efdf', 933)
    api_path = C/'persistent-string-promotion-v13-d12-static-builder-root-source-review-v1.json'
    api = load(api_path, '924e8070c69d6da18ad35af6d3513737a048aa1ec3e9ddf5de3fc1a9dcf21202', 35831)
    held = load(H/'generation.json', '73bddfe18feb6387dff46c57156855fa718af29db9d301c18f71a17c3e689388', 19371)
    manifest = load(H/'manifest.json', 'cf58aac6ec58cb6abfca0b6b1f16a53cefca11e49a51e5e10c8716ff7d800757', 5167)
    freeze = load(H/'freeze.json', '52c79afe8a1670f1625a73a3d219f9b2e8f7ff2aec6fc02c64ff858b3e2d5cb9', 1018)
    require(freeze['manifest']['sha256'] == ref(H/'manifest.json')['sha256'] and freeze['source_composition_peer_passed'] is True and freeze['own_packet_count'] == 15, 'held freeze/manifest/passed joins')
    require(len(manifest['selected_files']) == manifest['file_count'] == 11 and sum(v['bytes'] for v in manifest['selected_files'].values()) == manifest['file_bytes'] == 104902, 'held manifest finite count/bytes')
    for name, value in manifest['selected_files'].items():
        require(value['path'] == str(H/name), 'finite held member path: ' + name)
        read(value['path'], value['sha256'], value['bytes'])
    prior = json.loads(buffers[str(H/'independent-v1/review-v1.json')])
    prior_return = json.loads(buffers[str(H/'independent-v1/review-tool-return-v1.json')])
    require(prior['schema'] == 'promotion_v13_D12_actual_held_static_peer_review_v1' and prior['source_review_passed'] is True and prior['blocking_findings'] == [], 'frozen independent held review passed')
    require(prior_return['chunk_id'] == '3d2cac' and prior_return['exit_code'] == 0 and json.loads(prior_return['output'])['sha256'] == ref(H/'independent-v1/review-v1.json')['sha256'], 'frozen independent actual return joins review')
    require(manifest['selected_peer']['sha256'] == ref(H/'independent-v1/review-v1.json')['sha256'] and manifest['selected_generation']['sha256'] == ref(H/'generation.json')['sha256'], 'held selected peer/generation joins')
    require(held['actual_held_files'] == manifest['actual_held_files'] == api['held_output_references'], 'three held output descriptors agree')
    require(api['issuer'] == 'root' and api['source_review_passed'] is True and api['blocking_findings'] == [] and api['all_three_held_files_rederived_exactly'] is True, 'root API source review passed')
    require(api['held_generation'] == ref(H/'generation.json') and generation['builder_root_source_review'] == ref(api_path), 'root API/actual generation joins')
    require(api['input_metadata'] == held['checked_source_metadata'] == generation['input_metadata'], 'finite 37-input metadata maps agree as authenticated record claims')
    expected_api_map = {p:v['sha256'] for p,v in held['checked_source_metadata'].items()}
    expected_api_map.update({v['path']:v['sha256'] for v in held['actual_held_files'].values()})
    expected_api_map[str(H/'generation.json')] = ref(H/'generation.json')['sha256']
    expected_api_map[held['actual_parameters']['path']] = held['actual_parameters']['sha256']
    require(api['checked_files'] == expected_api_map and len(expected_api_map) == 42, 'API map exact 37 inputs plus held3/generation/parameters')
    require(generation['selected_builder'] == api['selected_builder'] and generation['parameters'] == api['parameters'] == held['actual_parameters'], 'actual builder and parameters agree')
    pure = load(generation['pure_derivation']['path'], generation['pure_derivation']['sha256'], generation['pure_derivation']['bytes'])
    require(pure == api['pure_API_audit'] == held['pure_API_audit'], 'actual root pure derivation equals frozen held audit')
    result = receipt['result']
    require(result['chunk_id'] == 'fc3f2f' and type(result['exit_code']) is int and result['exit_code'] == 0, 'actual canonical placement terminal return')
    out = json.loads(result['output'])
    require(out['source_generation'] == {'path':str(G/'generation.json'), **checked[str(G/'generation.json')]}, 'placement output authenticates generation')
    require(out['actual_source_files_written'] == generation['actual_source_files_written'] == 3 and out['actual_source_bytes_written'] == generation['actual_source_bytes_written'] == 33494, 'actual three source files / 33494 bytes')
    require(datetime.fromisoformat(api['recorded_utc']) <= datetime.fromisoformat(generation['started_utc']) <= datetime.fromisoformat(generation['finished_utc']), 'observed root API/placement chronology')
    require(generation['issuer'] == 'root', 'actual placement root issuer')
    canonical = held['future_canonical_descriptors_not_placed_here']
    expected = {v['path']:v['sha256'] for v in canonical.values()}
    require(set(generation['actual_outputs']) == set(expected) and len(expected) == 3, 'exact canonical three-path output set')
    for role, value in canonical.items():
        placed = generation['actual_outputs'][value['path']]
        require(placed['path'] == value['path'] and placed['sha256'] == value['sha256'], 'canonical descriptor: ' + role)
        raw = read(value['path'], value['sha256'], placed['bytes'])
        require(raw == buffers[held['actual_held_files'][role]['path']], 'canonical/held byte identity: ' + role)
        require(api['rederived_outputs'][value['path']] == {'sha256':value['sha256'],'bytes':len(raw)}, 'root API output identity: ' + role)
    template = json.loads(buffers[canonical['template']['path']])
    require(len(template['known_source_anchors']) == 48 and len(template['explicit_source_map_closures']) == 16, 'actual template 48 anchors / 16 shallow maps')
    pending = template['pending_pre_selection_descriptors']
    require(len(pending) == 6 and all(v is None for v in pending.values()), 'all six actual pending source authority slots null')
    require(prior['retained_old_pair_count'] == pure['retained_old_pair_count'] == 15721 and prior['static_carrier_count_not_final_SC'] == pure['static_carrier_count_not_final_SC'] == 15731, 'inherited reviewed old15721 retention and nonfinal carrier15731')
    old_path = E/'persistent-string-promotion-boundary-selection-v11-draft/assembler-source-v1/planner.draft04.py'
    old = read(old_path, '0c95c3390961da7f48e3a834e537045e5857fa5d5e60218e5d4d471ba5cf7194', 9830)
    new = buffers[canonical['planner']['path']]
    a,b = old.splitlines(keepends=True),new.splitlines(keepends=True)
    differing = [i for i,(x,y) in enumerate(zip(a,b)) if x != y]
    require(len(a) == len(b) and len(differing) == 1 and a[differing[0]].startswith(b'TEMPLATE=') and b[differing[0]].startswith(b'TEMPLATE='), 'only actual planner TEMPLATE line changed')
    trees = [ast.parse(old),ast.parse(new)]
    for tree in trees:
        tree.body = [n for n in tree.body if not(isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id == 'TEMPLATE')]
    require(ast.dump(trees[0],include_attributes=False) == ast.dump(trees[1],include_attributes=False), 'all non-TEMPLATE planner AST unchanged')
    assigned = next(n.value for n in ast.parse(new).body if isinstance(n,ast.Assign) and isinstance(n.targets[0],ast.Name) and n.targets[0].id == 'TEMPLATE')
    require(ast.literal_eval(assigned) == canonical['template'], 'actual planner binds exact canonical template')
    for record, label in [(api,'API'),(generation,'placement'),(prior,'prior peer')]:
        require(all(record[k] is False for k in ('execution_authorization','runtime_admission','proof_acceptance','full_port_complete')), label + ' carries no execution/runtime/proof/full authority')
        require(record['actual_final_SC_count'] is None and record['actual_final_SC_bytes'] is None, label + ' final SC unresolved')
    require(generation['canonical_planner_source_clearance_issued'] is False and generation['driver_bytes_generated'] is False and generation['payload_read_or_stat_performed'] is False and generation['generated_planner_driver_or_MAT_executed'] is False, 'placement source-only scope remains explicit')
    audit = {'schema':'promotion_v13_D12_canonical_static_independent_audit_v1','source_review_passed':True,'blocking_findings':[], 'checked_source_metadata':dict(sorted(checked.items())),'checks':checks,'check_count':len(checks),'actual_checked_files':dict(sorted(expected.items())),'actual_root_generation':ref(G/'generation.json'),'held_manifest':ref(H/'manifest.json'),'held_freeze':ref(H/'freeze.json'),'inherited_held_review':ref(H/'independent-v1/review-v1.json'),'root_API_review':ref(api_path),'actual_source_files':3,'actual_source_bytes':33494,'retained_old_pair_count':15721,'static_carrier_count_not_final_SC':15731,'actual_final_SC_count':None,'actual_final_SC_bytes':None,'canonical_peer_destination':str(D/'assembler-independent-v1/review.json'),'canonical_peer_written':False,'generated_planner_driver_or_MAT_executed':False,'selected_payload_read_or_stat_performed':False,'current_absence_or_resource_observed':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,'limitations':['The held composition review supplies the independently checked retention and map algebra; this audit authenticates that frozen review and exact actual placement, without re-executing any generated source.','The 37-input metadata map is compared as authenticated record content; only paths listed in checked_source_metadata were read in this audit. No map leaf recursion occurred.','The three-entry peer checked_files map excludes all offline audit, generation, root API, manifest and freeze records.','Future driver reviews, role contract, selection, census, resources, initial capture and later U/K/R admission remain separate. No current absence, resource or complete-fit claim.']}
    audit_ref = emit('audit.json',audit)
    peer = {'schema':'promotion_v13_concrete_retry_planner_independent_source_review_v1','issuer':'independent-source-review-agent','source_review_passed':True,'source_only':True,'blocking_findings':[],'checked_file_count':3,'checked_files':dict(sorted(expected.items())),'source':canonical['planner'],'actual_placed_sources_reauthenticated':True,'actual_root_source_generation':ref(G/'generation.json'),'all_non_template_planner_source_bytes_conserved':True,'pending_static_authority_slots':6,'all_pending_static_authority_slots_NULL':True,'old15721_monotonicity_recipe_independently_reviewed':True,'initial_SC_reserves_H_only':True,'later_U_K_R_admission_remains_required':True,'offline_builder_audit':ref(H/'manifest.json'),'offline_concrete_checks':{'path':audit_ref['path'],'sha256':audit_ref['sha256']},'current_role_contract_or_selection_or_binding_issued':False,'execution_authorization':False,'runtime_admission':False,'proof_acceptance':False,'full_port_complete':False,'scope':'Concrete three-output planner source clearance only. Offline references do not expand checked_files. Canonical peer placement remains root-owned. No current payload, absence, runtime admission or proof acceptance is supplied.'}
    peer_ref = emit('planner-peer.held.json',peer)
    print(json.dumps({'audit':audit_ref,'held_peer':peer_ref,'canonical_peer_destination':str(D/'assembler-independent-v1/review.json'),'checks':len(checks),'metadata_count':len(checked),'checked_file_count':3,'source_review_passed':True},sort_keys=True))

if __name__ == '__main__':
    main()
