"""Finite metadata draft only: no prepare, materialize, gate, scan or proof job."""
import datetime,hashlib,json
import select_metadata as S
def write(name,v):
 p=S.OUT/name;raw=S.encode(v)
 with p.open('xb')as f:f.write(raw)
 return {'path':str(p),'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}
def ref(p):return {'path':p,'sha256':S.state['pins'][p]['sha256']}
def artifact(name):
 p=S.OUT/name;return {'path':str(p),'sha256':hashlib.sha256(p.read_bytes()).hexdigest()}
alias='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3'
canonical=alias+'.12';pins={p:v['sha256']for p,v in sorted(S.state['pins'].items())if p!=alias}
source=S.E+'/persistent-string-promotion-boundary-builder-source-v2/materialize_boundary.py'
B={'__name__':'_draft_shape_only'};exec(compile(S.read(source),source,'exec'),B)
for p,h in pins.items():B['descriptor']({'path':p,'sha256':h})
bundle=json.loads((S.OUT/'auditor-bundle.json').read_bytes());baseline=S.doc(bundle['post_peer_absence']['path'])
root29=S.doc(bundle['root_disposition']['path']);assert root29['later_jobs']==[]and len(root29)==29
assert len(S.doc(root29['post_terminal_absence']['path']))==20 and len(baseline)==13
jobs=[];controls=set(baseline['required_absent_pids'])
for lane,sid,version in [('preservation',72360,'v1'),('portable',87689,'v2')]:
 obs=S.doc(S.E+'/hol-remaining100-success-'+lane+'-root-launch-'+version+'/root-evidence-observation.json')
 collection=obs['tool_collection'];outcome_ref=ref(S.E+'/hol-remaining100-success-'+lane+'-outer-v1/outer-outcome.json')
 start_ref=ref(S.E+'/hol-remaining100-success-'+lane+'-outer-v1/launch-start.json')
 outcome=S.doc(outcome_ref['path']);actual=S.doc(collection['path']);receipt=obs['receipt'];rr=S.doc(receipt['path'])
 assert obs['actual_tool_session']==actual['session_id']==sid and obs['actual_tool_exit_code']==outcome['outer_exit_code']==0
 assert outcome['receipt_refs']==[receipt]and outcome['all_command_receipts_listed']is True
 assert sorted(outcome['control_pids'])==sorted(obs['control_pids'])and rr['leader']['ppid']==outcome['runner_pid']
 controls.update(outcome['control_pids'])
 jobs.append({'session_id':sid,'role':'ordinary_proof_or_audit','collection':collection,'outcome':outcome_ref,'launch_start':start_ref,
 'collection_schema':actual['schema'],'outcome_schema':outcome['schema'],'exit_code':0,'receipt_refs':[receipt],
 'actual_command_count':1,'all_command_receipts_listed':True,'control_pids':sorted(outcome['control_pids']),'preservation':None})
decoder=S.doc(S.E+'/hol-remaining100-success-portable-root-launch-v2/root-evidence-observation.json')
binding={'schema':'persistent_string_promotion_v8_boundary_bindings_v1','issuer':'root','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),
 'input_refs':pins,'auditor_bundle':bundle,'post_disposition_jobs':jobs,'all_jobs_since_disposition_listed':True,'all_command_receipts_listed':True,
 'all_known_control_pids':sorted(controls),'preservation_session':72360,'verification_session':87689,
 'preservation_manifest':ref(S.E+'/hol-remaining100-success-preserved-v1/archive-manifest.json'),
 'verification_result':decoder['verification_report'],'parts_manifest':decoder['parts_manifest'],
 'archive_representation':{'mode':'whole','whole':decoder['archive'],'parts':[]},'proof_acceptance':False,'full_port_complete':False}
B['exact'](binding,B['BINDING_KEYS'],'17-field draft');assert len(binding)==17 and len(controls)==20
sizes=json.loads((S.OUT/'leaf-size-metadata-v1.json').read_bytes())
assert sizes['input_refs_sha256']==hashlib.sha256(S.encode(pins)).hexdigest()and sizes['all_sizes_observed']and not sizes['errors']and not sizes['files_at_or_above256MiB']
coverage=[]
def cover(name,values,alias_allowed=False):
 normalized={canonical if alias_allowed and p==alias else p:h for p,h in values.items()}
 missing=[{'path':p,'sha256':h}for p,h in normalized.items()if pins.get(p)!=h]
 coverage.append({'name':name,'count':len(values),'missing_or_conflicting':missing,'fixed_alias_view_required':alias_allowed and alias in values});assert not missing,name
plan=S.doc(B['SOURCES']['plan'][0]);base=S.doc(plan['base_plan']['path'])
cover('V8 source map',plan['source_inputs']);cover('V6 source map',base['source_pins'])
for key in ('source_root','portable_source_root'):cover(key,S.doc(B['SOURCES'][key][0])['checked_files'])
cover('V4 root986 recipe map',S.doc(base['root_recipe_review']['path'])['checked_files'])
for name,g in base['predecessors'].items():
 for key in ('pins','failure_control_sha256','command_inputs_sha256'):
  if key in g:cover('V6 '+name+' '+key,g[key],key=='command_inputs_sha256')
cover('auditor capture1160 input map',S.doc(bundle['capture_plan']['path'])['input_refs'])
cover('captured observation1162 map',S.doc(bundle['root_observation']['path'])['input_refs'])
for p in (S.C+'/hol-remaining100-completed-audit-post-root-source-review-v2.json',S.C+'/hol-remaining100-completed-audit-post-capture-root-source-review-v2.json',S.C+'/hol-remaining100-success-preservation-outer-root-disposition-v2.json',S.C+'/hol-remaining100-success-portable-outer-root-disposition-v2.json'):
 cover(p,S.doc(p)['checked_files'])
cover('decoder exact20 map',S.doc(S.E+'/hol-remaining100-success-portable-binding-v1/root-concrete-recipe.json')['exact_input_sha256'])
whitelist=S.doc(B['SOURCES']['precommand_failure_controls'][0]);cover('precommand separate11 controls',whitelist['checked_files'])
assert pins[whitelist['root_disposition']['path']]==whitelist['root_disposition']['sha256']
binding_ref=write('boundary-bindings.draft.json',binding)
coverage_ref=write('static-closure-coverage.json',{'schema':'boundary_selection_static_coverage_v1','checks':coverage,'all_listed_maps_covered':True,
 'root29_later_jobs_unchanged_empty':True,'full_absence_fields':20,'projection_fields':13,'dynamic_validator_closure_not_claimed':True,'actual_prepare_executed':False,'proof_acceptance':False,'full_port_complete':False})
metadata={p:v for p,v in S.state['reads'].items()if p in pins}
metadata_ref=write('verified-metadata-inventory.json',{'schema':'boundary_selection_verified_metadata_v1','files':metadata,
 'each_retained_read_SHA_verified':True,'oversized_prefix_refusals_separately_preserved':True,'proof_acceptance':False,'full_port_complete':False})
deferred={p:{'sha256':pins[p],'bytes_from_stat':sizes['observations'][p]['stat']['size'],'reason':S.state['deferred'][p]['reason']}for p in pins if p not in metadata}
deferred_ref=write('deferred-byte-capture.json',{'schema':'boundary_selection_deferred_input_bytes_v1','files':deferred,
 'root_must_hash_and_capture_actual_buffers_after_V3_clearance':True,'actual_prepare_executed':False,'proof_acceptance':False,'full_port_complete':False})
capsule={'schema':'persistent_string_promotion_actual_input_selection_capsule_draft_v1','status':'draft_pending_V3_alias_adapter_root_review_and_actual_byte_capture',
 'binding':binding_ref,'input_count':len(pins),'summed_stat_bytes':sizes['summed_stat_bytes'],'remaining_under2GiB':2*2**30-sizes['summed_stat_bytes'],
 'files_at_or_above256MiB':[],'static_coverage':coverage_ref,'verified_metadata':metadata_ref,'deferred_byte_capture':deferred_ref,
 'metadata_byte_verified_file_count':len(metadata),'deferred_byte_file_count':len(deferred),'size_observations':artifact('leaf-size-metadata-v1.json'),
 'alias_counterexample':artifact('alias-counterexample-v1.json'),'descriptor_only_historical_labels':artifact('descriptor-only-v6-labels.json'),
 'known_blockers':['V2 fixed-alias adapter failure requires reviewed V3 successor.','Root must hash/capture every actual selected buffer.','Full root prepare, fresh absence and independent final boundary review remain required.'],
 'post_disposition_sessions':[72360,87689],'precommand804e7a_is_separate_control_not_job':True,'historical_control_pid_count':20,
 'whole_archive_mode':True,'three_decoder_parts_also_selected':True,'raw_metadata_cache_is_supporting_data_outside_compact_manifest':True,
 'root_binding_issued':False,'actual_prepare_executed':False,'gate_issued':False,'fresh_absence_observed':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
capsule_ref=write('capsule-draft.json',capsule)
print(json.dumps({'binding':binding_ref,'capsule':capsule_ref,'input_count':len(pins),'stat_bytes':sizes['summed_stat_bytes'],
 'metadata_files':len(metadata),'deferred_files':len(deferred),'coverage_maps':len(coverage),'actual_prepare_executed':False},sort_keys=True))
