#!/usr/bin/env python3
"""Prepare inert V5 source records. No imports of proof runners or runtime scans."""
from pathlib import Path
import copy
import hashlib
import json
import shlex

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[3]
CLOUD = ROOT / 'verification/cloud'
OLD = CLOUD / 'evidence/persistent-string-promotion-launch-source-v4'
REPAIR = CLOUD / 'evidence/pool-copy0-loop-conversion-repair-source-v1'
MODULE = 'AguaLArenaPoolCopy0Loop'
OLD_HASH = '5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
NEW_HASH = '9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
BUILD = '/workspace/.proof-native/linux-persistent-string-promotion-v5'
LOG = '/workspace/.proof-native/cloud-bootstrap/persistent-string-promotion-v5.log'
OUTER = str(CLOUD / 'evidence/persistent-string-promotion-actual-launch-v5')
DEST = str(CLOUD / 'evidence/persistent-string-promotion-boundary-bindings-v5')
checks = {}


def check(name, condition):
    checks[name] = bool(condition)
    if not condition:
        raise AssertionError(name)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def read(path):
    data = Path(path).read_bytes()
    check('bounded:' + str(Path(path).relative_to(ROOT)) if str(path).startswith(str(ROOT) + '/') else 'bounded:' + str(path), len(data) <= 256 * 2**20)
    return data


def load(path):
    return json.loads(read(path))


def descriptor(path):
    data = read(path)
    return {'path': str(path), 'sha256': digest(data)}


def save(path, document):
    data = (json.dumps(document, indent=2, sort_keys=True, allow_nan=False) + '\n').encode()
    with Path(path).open('xb') as stream:
        stream.write(data)
    return {'path': str(path), 'sha256': digest(data)}


old_plan_path = CLOUD / 'persistent-string-promotion-linux-dependencies-v4.json'
old_pins_path = CLOUD / 'persistent-string-promotion-linux-source-pins-v4.json'
old_plan = load(old_plan_path)
old_pins = load(old_pins_path)
new_plan = copy.deepcopy(old_plan)
new_pins = copy.deepcopy(old_pins)
check('original_loop_plan_hash', old_plan['modules'][MODULE]['sha256'] == OLD_HASH)
check('original_loop_pin', old_pins[MODULE] == OLD_HASH)
check('additive_candidate_hash', digest(read(REPAIR / 'after' / (MODULE + '.v'))) == NEW_HASH)
check('canonical_not_replaced_during_preparation', digest(read(ROOT / 'rocq' / (MODULE + '.v'))) == OLD_HASH)
new_plan['modules'][MODULE]['sha256'] = NEW_HASH
new_pins[MODULE] = NEW_HASH
check('694_modules_preserved', new_plan['module_count'] == len(new_plan['order']) == len(new_plan['modules']) == len(new_pins) == 694)
check('6675_edges_preserved', sum(len(row['imports']) for row in new_plan['modules'].values()) == 6675)
check('only_loop_module_record_changed', [name for name in old_plan['modules'] if old_plan['modules'][name] != new_plan['modules'][name]] == [MODULE])
check('only_loop_pin_changed', [name for name in old_pins if old_pins[name] != new_pins[name]] == [MODULE])
check('plan_other_fields_identical', {k:v for k,v in old_plan.items() if k != 'modules'} == {k:v for k,v in new_plan.items() if k != 'modules'})
seen = set()
source_bytes = 0
for name in new_plan['order']:
    row = new_plan['modules'][name]
    check('topological:' + name, set(row['imports']) <= seen)
    seen.add(name)
    path = Path(row['path'])
    if not path.is_absolute():
        path = ROOT / path
    data = read(path)
    source_bytes += len(data)
    check('current_v4_source:' + name, digest(data) == old_plan['modules'][name]['sha256'] == old_pins[name])
check('complete_source_read_bounded', source_bytes <= 2 * 2**30)
old_reuse_path = OLD / 'original583-reuse-derivation.json'
old_reuse = load(old_reuse_path)
origin = old_reuse['origin_candidate_metadata']
reusable = set()
for name in new_plan['order']:
    row, prior = new_plan['modules'][name], origin.get(name)
    if prior and prior['source_sha256'] == row['sha256'] and set(prior['imports']) == set(row['imports']) and set(row['imports']) <= reusable:
        reusable.add(name)
fresh = [name for name in new_plan['order'] if name not in reusable]
check('same577_original_reuse', len(reusable) == 577 and reusable == set(old_reuse['source_topology_reuse_candidates']))
check('same117_fresh', len(fresh) == 117 and fresh == old_reuse['fresh_compile_in_order'])
check('loop_is_fresh', MODULE in fresh and MODULE not in reusable)
plan_ref = save(CLOUD / 'persistent-string-promotion-linux-dependencies-v5.json', new_plan)
pins_ref = save(CLOUD / 'persistent-string-promotion-linux-source-pins-v5.json', new_pins)
request = load(OLD / 'expected-request.json')
old_request = copy.deepcopy(request)
request.update(build=BUILD, plan=plan_ref['path'], source_pins=pins_ref['path'])
check('request_only_three_paths_change', {k for k in request if request[k] != old_request[k]} == {'build', 'plan', 'source_pins'})
check('request_float_argument_types_preserved', all(type(request[k]) is float for k in ['compile_seconds','compile_rss_gib','audit_seconds','audit_rss_gib','reserve_gib']))
request_ref = save(HERE / 'expected-request.json', request)
old_recipe = load(OLD / 'concrete-launch-recipe.json')
argv = list(old_recipe['producer_argv'])
for flag, value in [('--plan', plan_ref['path']), ('--source-pins', pins_ref['path']), ('--build', BUILD)]:
    argv[argv.index(flag) + 1] = value
producer = descriptor(CLOUD / 'rocq_extend_partial_v3.py')
check('producer_byte_identical', producer == old_recipe['producer'])
check('resource_contract_byte_semantics_unchanged', request['resource_contract'] == old_request['resource_contract'])
recipe = {
    'schema':'persistent_string_promotion_v5_inert_recipe_v1',
    'cwd':str(ROOT), 'environment':{'PYTHONDONTWRITEBYTECODE':'1'},
    'producer':producer, 'producer_argv':argv,
    'producer_shell_rendering_for_review_only':shlex.join(argv),
    'producer_argv_is_not_a_direct_launch_authorization':True,
    'plan':plan_ref, 'pins':pins_ref, 'expected_request':request_ref,
    'resource_contract':request['resource_contract'],
    'fresh_build':BUILD, 'proposed_outer_log':LOG, 'proposed_outer_evidence':OUTER,
    'proposed_boundary_outputs':DEST,
    'python_historical_identity':old_recipe['python_historical_identity'],
    'python_identity_rechecked_now':False, 'root_must_check_python_at_launch':True,
    'minimum_headroom_bytes':11 * 2**30, 'minimum_free_disk_bytes':4 * 2**30,
    'shared_proof_lock':'/workspace/.proof-linux/proof.lock',
    'ready':False, 'serial_slot_assigned':False, 'execution_authorization':False,
    'outer_launcher_created':False, 'fresh_paths_inspected_or_created':False,
    'compiler_launch_authorized':False, 'proof_acceptance':False, 'full_port_complete':False,
}
recipe_ref = save(HERE / 'concrete-launch-recipe.json', recipe)
reuse_ref = save(HERE / 'original583-reuse-derivation.json', {
    'schema':'persistent_string_promotion_v5_source_only_reuse_derivation_v1',
    'prior_metadata':descriptor(old_reuse_path),
    'original_partial583_certificate_sha256':old_reuse['original_partial583_certificate_sha256'],
    'original_reviewed_modules':583, 'reuse_count':577, 'fresh_count':117,
    'reuse_in_new_topological_order':[name for name in new_plan['order'] if name in reusable],
    'fresh_compile_in_order':fresh,
    'algorithm':'Finite source-hash/import-equality/dependency-closed selection matching frozen rocq_extend.select_reuse. No origin artifact reads.',
    'failed_extension_reuse_authorized':False, 'actual_origin_receipt_chain_replayed':False,
    'current_original_artifact_bytes_rehashed':False,
    'proof_acceptance':False, 'full_port_complete':False,
})
delta_ref = save(HERE / 'source-delta.json', {
    'schema':'persistent_string_promotion_v5_source_delta_v1',
    'old_plan':descriptor(old_plan_path), 'old_pins':descriptor(old_pins_path),
    'new_plan':plan_ref, 'new_pins':pins_ref,
    'only_changed_module':MODULE, 'old_source_sha256':OLD_HASH, 'new_source_sha256':NEW_HASH,
    'repair_diagnosis':descriptor(REPAIR / 'diagnosis.json'),
    'repair_independent_review':descriptor(REPAIR / 'independent-source-review.json'),
    'repair_checker_review':descriptor(REPAIR / 'independent-checker-review.json'),
    'remaining_six_review':descriptor(REPAIR / 'remaining-six-bind-pattern-review.json'),
    'canonical_source_replaced':False, 'module_count':694, 'import_edges':6675,
    'all_other_source_hashes_and_imports_unchanged':True,
    'proof_acceptance':False, 'full_port_complete':False,
})
candidate = {
    'schema':'persistent_string_promotion_v5_recovery_source_plan_v1',
    'status':'inert_source_preparation_pending_v4_whole_preservation_and_fresh_runtime_boundary',
    'plan':plan_ref, 'pins':pins_ref, 'concrete_recipe':recipe_ref,
    'expected_request':request_ref, 'command_argv':argv, 'producer':producer,
    'source_delta':delta_ref, 'reuse_derivation':reuse_ref,
    'source_modules':694, 'import_edges':6675, 'expected_reuse':577, 'expected_fresh':117,
    'expected_recursive_kernel_modules':694,
    'resource_contract':request['resource_contract'],
    'destinations':{'build':BUILD,'log':LOG,'outer_evidence':OUTER,'boundary_outputs':DEST},
    'baseline_partial_result':{'path':request['partial_result'],'sha256':request['partial_result_sha256']},
    'failed_v4_generation_reusable_or_accepted':False,
    'observed_v4_progress':{'completed':687,'reused_original':577,'fresh_compiled':110,'failed_module':MODULE,'failed_session':35992,'kernel_audit_performed':False},
    'actual_anchors':{key:None for key in ['v4_whole_generation_manifest','v4_preservation_collections','v4_independent_preservation_review','v4_root_preservation_disposition','complete_post_disposition_history','fresh_root_absence','independent_final_boundary_review','fresh_one_shot_gate','v5_guard_source_review','v5_outer_source_review']},
    'runtime_dependencies':[
        'Root whole-preservation closure for failed V4 session35992: whole manifest, actual preservation terminal collections, independent preservation review and root unusable-as-origin disposition.',
        'After preservation closure, root replaces only canonical Copy0Loop source with reviewed candidate9b8dff6f and verifies all694 sources against V5 pins.',
        'Add V4 session35992 with all113 command receipts and observed per-attempt controls to existing post-disposition history, followed by every actual preservation or other intervening command job.',
        'Retarget reviewed V9 guard/outer and materializer source constants/reviews to V5 recipe and fresh output paths; preserve existing validation algorithms and fail-closed schemas.',
        'Root and independent source reviews of the finite V5 retarget, then complete physical input passes, fresh whole control/group absence and independent actual boundary review.',
        'Fresh root one-shot serial gate after all actual history, current Python/toolchain/source identity checks, >=11GiB effective headroom, >=4GiB free disk, fresh paths and shared lock checks.',
        'Run unchanged producer through reviewed root guard only; revalidate original583 lineage, copy577 original modules, compile117 fresh, run both coqdep passes and recursive kernel audit694.',
    ],
    'current_known_control_lower_bound':{'leader_count':349,'control_count':25,'status':'metadata lower bound before any subsequent preservation job; no current process-absence claim'},
    'ready':False, 'compiler_launch_authorized':False, 'execution_authorization':False,
    'proof_tools_executed':False, 'actual_job_started':False, 'proof_lock_acquired':False,
    'proof_acceptance':False, 'full_port_complete':False,
}
candidate_ref = save(CLOUD / 'persistent-string-promotion-launch-candidate-v5.json', candidate)
report = {
    'schema':'persistent_string_promotion_v5_source_preparation_checks_v1',
    'check_count':len(checks), 'all_passed':all(checks.values()), 'checks':checks,
    'source_bytes_checked':source_bytes, 'candidate':candidate_ref,
    'source_plan_currently_requires_candidate_promotion':True,
    'no_proof_tool_import_or_subprocess':True, 'no_current_origin_artifact_or_archive_read':True,
    'no_runtime_destination_probe':True, 'no_fresh_process_scan':True,
    'proof_acceptance':False, 'full_port_complete':False,
}
report_ref = save(HERE / 'source-checks.json', report)
print(json.dumps({'candidate':candidate_ref,'checks':report_ref,'check_count':len(checks),'all_passed':True,'plan':plan_ref,'pins':pins_ref,'request':request_ref,'proof_acceptance':False,'full_port_complete':False},indent=2,sort_keys=True))
