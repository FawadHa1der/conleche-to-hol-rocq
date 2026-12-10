"""Source/metadata-only V5 boundary templates. No physical-input traversal."""
from pathlib import Path
import ast
import copy
import hashlib
import json

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[3]
C=ROOT/'verification/cloud'
E=C/'evidence'
PREFIX='persistent-string-promotion-'
old_binding_path=E/(PREFIX+'boundary-selection-v4/boundary-bindings.draft.json')
generation_path=E/(PREFIX+'recovery-gate-source-v10/source-generation-integrated.json')
materializer_path=E/(PREFIX+'boundary-builder-source-v5/materialize_boundary.py')
metadata_reads=[]


def read(path):
    path=Path(path)
    if not str(path).startswith(str(C)+'/'):
        raise ValueError('outside explicit source/metadata namespace')
    raw=path.read_bytes()
    if len(raw)>16*2**20:
        raise ValueError('source/metadata input bound')
    metadata_reads.append({'path':str(path),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)})
    return raw


def load(path):return json.loads(read(path))
def ref(path,sha=None):return {'path':str(path),'sha256':sha}
def saved(path,value):
    data=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode()
    with Path(path).open('xb') as out:out.write(data)
    return ref(path,hashlib.sha256(data).hexdigest())


baseline=load(old_binding_path)
generation=load(generation_path)
plan=load(generation['plan']['path'])
materializer=read(materializer_path)
assert hashlib.sha256(materializer).hexdigest()=='43efb916bc0ecc66a704a8bf9ad2314df7a9eb0a8577308126f287f6c0e87037'
tree=ast.parse(materializer)
source_node=next(node for node in tree.body if isinstance(node,ast.Assign) and any(isinstance(target,ast.Name) and target.id=='SOURCES' for target in node.targets))
materializer_sources=ast.literal_eval(source_node.value)
old_sha='5bad3e10542268a6987daba1ef9b764848120fa87b06d6d1fc3dc94e49f29e3f'
new_sha='9b8dff6f7dbe6b9d83e973e67414a9d0deb6283a9e2d33b5416796b52c20daa6'
canonical=str(ROOT/'rocq/AguaLArenaPoolCopy0Loop.v')
before=str(E/'pool-copy0-loop-conversion-repair-source-v1/before/AguaLArenaPoolCopy0Loop.v')
seed=copy.deepcopy(baseline['input_refs'])
assert seed[canonical]==old_sha and plan['source_inputs'][canonical]==new_sha
seed.pop(canonical)
seed[before]=old_sha
known={**plan['source_inputs'],**{path:sha for path,sha in materializer_sources.values()}}
known.update({generation[k]['path']:generation[k]['sha256'] for k in ['plan','guard','outer','helper']})
known[str(materializer_path)]=hashlib.sha256(materializer).hexdigest()
original_disposition=ref(C/(PREFIX+'generation4-failure-preservation-root-disposition-v1.json'),'44bb7ca413a9e34cc809935f3fccf20de15be7881c905776f4f79be8a2af1c08')
known[original_disposition['path']]=original_disposition['sha256']
for path,sha in known.items():
    if path in seed and seed[path]!=sha:
        raise ValueError('unreviewed descriptor conflict: '+path)
    seed[path]=sha
assert seed[canonical]==new_sha and seed[before]==old_sha
assert all(seed[path]==sha for path,sha in baseline['input_refs'].items() if path!=canonical)
seed_ref=saved(HERE/'seed-input-refs.json',seed)

future={
 'selection':str(E/(PREFIX+'boundary-selection-v5/boundary-bindings.draft.json')),
 'materializer':str(materializer_path),
 'materializer_review':str(C/(PREFIX+'boundary-builder-root-source-review-v5.json')),
 'bindings':str(E/(PREFIX+'boundary-bindings-v5')),
 'capture_source':str(E/(PREFIX+'boundary-preparation-source-v4/prepare.py')),
 'capture_source_review':str(C/(PREFIX+'boundary-preparation-root-source-review-v4.json')),
 'capture_request':str(C/(PREFIX+'boundary-preparation-root-disposition-v5.json')),
 'capture_output':str(E/(PREFIX+'boundary-preparation-v5')),
 'capture_collection':str(E/(PREFIX+'boundary-preparation-root-launch-v5/tool-terminal-collection.json')),
 'capture_acceptance':str(C/(PREFIX+'boundary-preparation-root-actual-acceptance-v5.json')),
 'absence_source':str(E/(PREFIX+'final-absence-source-v4/collector.py')),
 'absence_source_review':str(C/(PREFIX+'final-absence-root-source-review-v4.json')),
 'absence_activation':str(C/(PREFIX+'final-absence-root-disposition-v5.json')),
 'absence_output':str(E/(PREFIX+'final-absence-v5')),
 'absence_collection':str(E/(PREFIX+'final-absence-root-launch-v5/tool-terminal-collection.json')),
 'boundary_source':str(E/(PREFIX+'final-boundary-review-source-v3/review.py')),
 'boundary_source_review':str(C/(PREFIX+'final-boundary-review-root-source-review-v3.json')),
 'boundary_capsule':str(C/(PREFIX+'final-boundary-review-root-capsule-v5.json')),
 'boundary_output':str(E/(PREFIX+'final-boundary-review-v5')),
 'boundary_collection':str(E/(PREFIX+'final-boundary-review-root-launch-v5/tool-terminal-collection.json')),
 'boundary_acceptance':str(C/(PREFIX+'final-boundary-review-root-actual-acceptance-v5.json')),
 'writer_source':str(E/(PREFIX+'gate-materialization-source-v2/materialize.py')),
 'writer_source_review':str(C/(PREFIX+'gate-materialization-root-source-review-v2.json')),
 'writer_request':str(C/(PREFIX+'gate-materialization-root-request-v5.json')),
 'writer_output':str(E/(PREFIX+'gate-materialization-v5')),
 'writer_collection':str(E/(PREFIX+'gate-materialization-root-launch-v5/tool-terminal-collection.json')),
 'writer_acceptance':str(C/(PREFIX+'gate-materialization-root-actual-acceptance-v5.json')),
 'writer_post_source':str(E/(PREFIX+'gate-materialization-root-post-source-v2/review.py')),
 'writer_post_output':str(E/(PREFIX+'gate-materialization-root-post-v5')),
 'gate':str(E/(PREFIX+'boundary-bindings-v5/root-one-shot-gate.json')),
}


def pending_job(session,role,count,code,collection_schema,outcome_schema,preservation):
    return {'session_id':session,'role':role,'collection':None,'outcome':None,'launch_start':None,
            'collection_schema':collection_schema,'outcome_schema':outcome_schema,'exit_code':code,
            'receipt_refs':None,'actual_command_count':count,'all_command_receipts_listed':False,
            'control_pids':None,'preservation':preservation}


new_jobs=[
 pending_job(35992,'ordinary_proof_or_audit',113,1,'persistent_string_promotion_actual_tool_terminal_collection_v4','persistent_string_promotion_actual_outer_outcome_v4',original_disposition),
 pending_job(None,'whole_failed_generation_preservation',1,1,'promotion_generation4_preservation_actual_tool_terminal_collection_v1','promotion_generation4_preservation_outer_outcome_v1',None),
 pending_job(46479,'whole_failed_generation_preservation',1,0,'promotion_generation4_preservation_actual_tool_terminal_collection_v1','promotion_generation4_preservation_outer_outcome_v1',None),
]
# The original proof collection schema is an unresolved descriptor dependency,
# not an inferred actual schema; root must copy its frozen collected schema.
new_jobs[0]['collection_schema']=None
binding=copy.deepcopy(baseline)
binding.update(issuer=None,recorded_utc=None,input_refs=seed,
               post_disposition_jobs=copy.deepcopy(baseline['post_disposition_jobs'])+new_jobs,
               all_jobs_since_disposition_listed=False,all_command_receipts_listed=False,all_known_control_pids=None)
assert len(binding)==17 and binding['schema']=='persistent_string_promotion_v8_boundary_bindings_v1'
binding_ref=saved(HERE/'binding.template.json',binding)

capture_request=load(E/(PREFIX+'boundary-preparation-source-v3/root-request-template.json'))
capture_request.update(issuer=None,issued_utc=None,source=ref(future['capture_source']),binding=ref(future['selection']),
                       materializer=ref(materializer_path,hashlib.sha256(materializer).hexdigest()),
                       materializer_root_source_review=ref(future['materializer_review']),runner_root_source_review=ref(future['capture_source_review']))
capture_request_ref=saved(HERE/'capture-root-request.template.json',capture_request)

commands={}
for role,baseline_path,source_key,authority_key,authority_field in [
 ('capture','boundary-preparation-source-v3/command-template.json','capture_source','capture_request','root_request_path'),
 ('absence','final-absence-source-v3/command-template.json','absence_source','absence_activation','root_disposition_path'),
 ('boundary','final-boundary-review-source-v2/command-template.json','boundary_source','boundary_capsule','capsule_path'),
 ('writer','gate-materialization-source-v1/command-template.json','writer_source','writer_request','root_request_path'),
]:
    command=load(E/(PREFIX+baseline_path))
    command['argv'][5]=future[source_key]
    command['argv'][6:9]=[None,None,None]
    command[authority_field]=future[authority_key]
    command['only_null_argument']='Inert source draft: argv6/7 source hashes remain null until source freeze; argv8 authority hash remains null until root issuance. Not executable.'
    commands[role]=saved(HERE/(role+'-command.template.json'),command)
guard=load(E/(PREFIX+'gate-materialization-source-v1/guard-command-template.json'))
guard['argv'][5]=generation['guard']['path'];guard['argv'][6]=generation['guard']['sha256'];guard['argv'][7]=future['gate'];guard['argv'][8]=None
guard['guard']=generation['guard'];guard['outer']=generation['outer']
commands['guard']=saved(HERE/'guard-command.template.json',guard)

packet={
 'schema':'persistent_string_promotion_v5_boundary_selection_source_plan_v1',
 'status':'inert_metadata_seed_and_templates_only_pending_complete_root_history_and_source_successors',
 'baseline_binding':ref(old_binding_path,hashlib.sha256(read(old_binding_path)).hexdigest()),
 'selected_v10_generation':generation,'final_v5_materializer':ref(materializer_path,hashlib.sha256(materializer).hexdigest()),
 'source_root_review':ref(*materializer_sources['source_root']),'source_peer_review':ref(*materializer_sources['source_peer']),
 'seed_input_refs':seed_ref,'binding_template':binding_ref,'capture_root_request_template':capture_request_ref,'command_templates':commands,
 'future_paths':future,
 'source_only_seed_count':len(seed),'source_only_seed_is_complete':False,'complete_input_count':None,'complete_input_bytes':None,
 'physical_capture_limits':{'max_files':8192,'max_leaf_bytes':256*2**20,'max_total_bytes':2*2**30,'required_complete_read_passes':2},
 'expected_history':{'baseline_jobs':2,'new_jobs':3,'total_jobs':5,'actual_new_command_receipts':115,
                     'post_disposition_sessions':[35992,46479,72360,87689],'leaders':351,'control_pids':33,
                     'null_job_identity':'Exact collection descriptor; null remains null in full job and failed disposition.'},
 'original35992_root_disposition':original_disposition,
 'null_archive_root_disposition':None,
 'minimal_source_adaptations':[
   {'component':'capture','predecessor':str(E/(PREFIX+'boundary-preparation-source-v3/prepare.py')),'successor':future['capture_source'],
    'changes':'Only selected paths/hash constants plus exact final EXPECTED_FILES/EXPECTED_BYTES after complete metadata selection. Preserve all24 functions and Capture class, both full reads, identity checks, exclusive writes,17/14 schemas and seven-tuple prepare interface.'},
   {'component':'absence','predecessor':str(E/(PREFIX+'final-absence-source-v3/collector.py')),'successor':future['absence_source'],
    'changes':'Fresh paths/refs and recovery424a; exactly three validate_prepared literal changes: sessions to[35992,46479,72360,87689], leader count236→351, control count20→33. No process-reading or raw-stat predicate changes.'},
   {'component':'independent_boundary','predecessor':str(E/(PREFIX+'final-boundary-review-source-v2/review.py')),'successor':future['boundary_source'],
    'changes':'Selected builder/capture/collector/template/review/acceptance paths and hashes only; keep canonical capture, complete second replay, seven-tuple prepare comparison and independent raw scan reparse.'},
   {'component':'gate_writer','predecessor':str(E/(PREFIX+'gate-materialization-source-v1/materialize.py')),'successor':future['writer_source'],
    'changes':'Fresh V5 selection/request/capsule/report/acceptance/output and final V5 builder refs only; unchanged exact collection checks, complete physical rereads, late root gate time rule, one-shot exclusive writer.'},
   {'component':'writer_root_review','predecessor':str(E/(PREFIX+'gate-materialization-root-post-source-v1/review.py')),'successor':future['writer_post_source'],
    'changes':'Fresh writer/source-review/command/guard-template/collection/acceptance constants only; retain full raw terminal and complete writer input/identity journal verification.'},
 ],
 'required_metadata_before_capture':[
   'Final V5 materializer independent/root source clearance.',
   'Original35992 actual collected failure/outcome/start plus all113 exact command receipt descriptors and five observed attempt controls.',
   'Synchronous null failedarchive complete eleven-field collection/outcome/start, its one exact receipt and four observed attempt controls, separate exact13 root/peer whole-preservation records.',
   'Successful46479 complete collection/outcome/start, one receipt, four observed attempt controls, provenanced archive/manifest/equal inventories and both exact13 preservation relations.',
   'Complete transitive input map for all root/peer checked maps and receipt inputs/outputs; preserve every predecessor descriptor except exact old canonical Loop mapping.',
   'Map only canonicalLoop/old5bad to retainedbefore/old5bad; retain currentcanonical/new9b. Apply the reviewed source migration, never generic hash replacement.',
   'Close all pending template descriptors and set actual5job assertions/control union only after full root metadata selection; derive exact input count/bytes before capture source freeze.',
 ],
 'dispatch_sequence':[
   'Freeze complete selection and constant/literal source successors; independently review and root-clear them.',
   'Root issues exact capture request; collect full exec start/all polls/terminal; capture performs both physical reads and exact V5 pure prepare; root verifies journals and accepts preparation.',
   'Root assigns a fresh scan slot, issues activation, obtains complete raw351/33 absence and exact terminal collection; include any real intervening job before proceeding.',
   'Root issues complete independent boundary capsule; peer rereads and replays V5 preparation and raw scan; root accepts exact actual terminal.',
   'Root issues fresh writer request; writer authenticates complete inputs and writes one-shot gate; root verifies exact writer terminal and journals.',
   'Dispatch only frozen V10 guard with new gate hash. Guard performs its final source/resource/absence admission and unchanged producer runs577reuse+117fresh+694recursive audit.',
 ],
 'future_authority_hashes_pending':True,'actual_binding_created':False,'actual_physical_inputs_read':False,
 'runtime_destination_paths_probed':False,'process_scan_performed':False,'proof_lock_acquired':False,
 'compiler_launch_authorized':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False,
}
plan_ref=saved(HERE/'selection-plan.json',packet)
checks={
 'baseline_all_noncanonical_descriptors_preserved':all(seed[p]==h for p,h in baseline['input_refs'].items() if p!=canonical),
 'sole_old_current_pair_migrated':seed[canonical]==new_sha and seed[before]==old_sha,
 'all_declared_v10_source_controls_present':all(seed[p]==h for p,h in plan['source_inputs'].items()),
 'all_final_v5_materializer_sources_present':all(seed[p]==h for p,h in materializer_sources.values()),
 'exact17_binding_schema_preserved':set(binding)==set(baseline),
 'original_HOL_bundle_and_archive_metadata_unchanged':all(binding[k]==baseline[k] for k in ['auditor_bundle','preservation_session','verification_session','preservation_manifest','verification_result','parts_manifest','archive_representation']),
 'first_two_history_jobs_identical':binding['post_disposition_jobs'][:2]==baseline['post_disposition_jobs'],
 'five_jobs_and_real_null_session':len(binding['post_disposition_jobs'])==5 and binding['post_disposition_jobs'][3]['session_id'] is None,
 '115_new_receipts_declared_but_unbound':sum(j['actual_command_count'] for j in new_jobs)==115 and all(j['receipt_refs'] is None for j in new_jobs),
 'source_only_no_complete_boundary_claim':not packet['source_only_seed_is_complete'] and binding['issuer'] is None and binding['recorded_utc'] is None and binding['all_known_control_pids'] is None,
 'seed_within_file_count_bound':len(seed)<=8192,
 'future_finalcounts_unset':packet['complete_input_count'] is None and packet['complete_input_bytes'] is None,
}
assert all(checks.values())
result=saved(HERE/'source-checks.json',{'schema':'persistent_string_promotion_v5_boundary_selection_source_checks_v1','checks':checks,'all_passed':True,
 'check_count':len(checks),'source_metadata_reads':metadata_reads,'no_referenced_payload_read_or_stat':True,'source_only_seed_count':len(seed),
 'proof_acceptance':False,'full_port_complete':False})
print(json.dumps({'plan':plan_ref,'checks':result,'checks_passed':len(checks),'seed_count':len(seed),'actual_boundary_created':False},indent=2))
