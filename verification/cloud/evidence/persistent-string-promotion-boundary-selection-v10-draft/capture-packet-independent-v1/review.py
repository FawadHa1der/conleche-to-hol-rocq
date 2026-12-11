"""Independent held capture-packet composition review; own in-memory fixtures."""
import ast,copy,hashlib,json
from pathlib import Path
R=Path('/workspace/conleche-to-hol-rocq');E=R/'verification/cloud/evidence';D=E/'persistent-string-promotion-boundary-selection-v10-draft';A=D/'capture-packet-source-v1';H=Path(__file__).parent
checked={};checks=[]
def ck(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def refuse(label,call):
 try:call()
 except(ValueError,KeyError,TypeError,AssertionError):checks.append(label);return
 raise AssertionError('unexpected acceptance: '+label)
def read(p,h=None):
 p=Path(p);b=p.read_bytes();sha=hashlib.sha256(b).hexdigest()
 ck('bounded exact source metadata '+p.name,len(b)<=32*2**20 and(h is None or h==sha))
 ck('consistent source pin '+p.name,str(p)not in checked or checked[str(p)]==sha);checked[str(p)]=sha;return b
def doc(p,h=None):return json.loads(read(p,h))
def enc(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def ref(p,b):return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
manifest=doc(A/'manifest.json','701d36488964606b03cfc53d2364c567b168690a56ca03f8f4825b3990d84fa5')
freeze=doc(A/'freeze.json','f129da7684fd83301a8ef685dddad225cc23dbd389f3324c371f2e948bcfcd4c')
for p,h in manifest['files'].items():read(p,h)
raw=read(A/'build.py','39fba8d1d8358ec4d28ea47c0f87941eb549a281ca401d2d36d3683b7ebcc6c9')
ns={'__name__':'_independent_capture_packet'}
exec(compile(raw,str(A/'build.py'),'exec',dont_inherit=True,optimize=0),ns)
static={}
def metadata_ref(r):
 b=read(r['path'],r['sha256']);static[r['path']]=b;return b
for r in [*ns['FIXED'].values(),*ns['BASELINES'].values()]:metadata_ref(r)
binder={'__name__':'_independent_fixed_binder'}
exec(compile(static[ns['FIXED']['binder']['path']],ns['FIXED']['binder']['path'],'exec',dont_inherit=True,optimize=0),binder)
fixed={k:json.loads(metadata_ref(r))for k,r in binder['FIXED'].items()}
known_parameters=json.loads(static[ns['FIXED']['known_parameters']['path']]);proposal=json.loads(static[ns['FIXED']['path_proposal']['path']])['paths']
downstream={'__name__':'_independent_fixed_downstream'};core2={'__name__':'_independent_fixed_core2'}
exec(compile(static[ns['FIXED']['downstream']['path']],ns['FIXED']['downstream']['path'],'exec',dont_inherit=True,optimize=0),downstream)
exec(compile(static[ns['FIXED']['core2']['path']],ns['FIXED']['core2']['path'],'exec',dont_inherit=True,optimize=0),core2)
runtime_refs={k:v for k,v in known_parameters['dependencies'].items()if v is not None}
runtime_refs.update(summary_source=downstream['SUMMARY_SOURCE'],summary_policy=downstream['POLICY'])
for r in runtime_refs.values():metadata_ref(r)
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
F=str(H/'FICTIONAL_RECORDS_NOT_WRITTEN')
def fixture(omit=None):
 # Construct every fictional observation/selection record here, without using
 # either author's fixture or the binder's build_records entrypoint.
 m=dict(static);known={k:v for k,v in runtime_refs.items()if v['path']!=omit};pins={};rows={}
 def add_pin(path,sha,size):
  pins[path]=sha;rows[path]={'declared_sha256':sha,'size':size,'lstat_snapshot':{'size':size}}
 for part in fixed['parts']['parts']:
  path=str(Path(binder['FIXED']['parts']['path']).parent/part['name']);add_pin(path,part['sha256'],part['bytes'])
 for r in known.values():add_pin(r['path'],r['sha256'],len(m[r['path']]))
 # Two additional fictional leaves exercise a different domain and zero-size.
 add_pin(F+'/empty','1'*64,0);add_pin(F+'/quoted\"-é','2'*64,137)
 def retain(name,value):
  b=enc(value);r=ref(F+'/'+name,b);m[r['path']]=b;return r
 peer={'source_review_passed':True,'blocking_findings':[],'checked_files':{binder['DRIVER']['path']:binder['DRIVER']['sha256']},**FALSE}
 peer_ref=retain('driver-peer.json',peer)
 root={'issuer':'root','recorded_utc':'2032-04-05T06:07:00+00:00','source_review_passed':True,'blocking_findings':[],'checked_files':peer['checked_files'],'independent_source_review':peer_ref,**FALSE}
 root_ref=retain('driver-root.json',root)
 config={'schema':'persistent_string_promotion_selection_v10_held_configuration_v1','known_source_anchors':known,'pending_pre_selection_descriptors':{}}
 config_ref=retain('configuration.resolved.json',config)
 declaration={'schema':'promotion_v13_initial_physical_selection_declaration_v1','input_refs':dict(sorted(pins.items())),'file_count':len(pins),'physical_bytes':None,'binding_recorded_utc':None,'generated_history':None,**{k:False for k in ('exact_payload_contents_hashed','payload_stat_census_performed','all_later_controls_counted','complete_phase_budget_admitted','concrete_runtime_binding_emitted')},**FALSE}
 decl_ref=retain('declaration.json',declaration)
 total=0;envelope=0
 for p in sorted(pins):size=rows[p]['size'];envelope=max(envelope,total+2*size);total+=size
 census={'schema':'promotion_v13_source_resolution_advisory_stat_census_v1','rows':rows,'file_count':len(pins),'physical_bytes':total,'largest_leaf_bytes':max(row['size']for row in rows.values()),'sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes':envelope,**{k:False for k in ('exact_selected_payload_hashes_verified','selected_nonmetadata_payload_contents_read','whole_map_identity_or_current_absence_accepted','generated_history_and_later_controls_counted','final_phase_budget_admitted','python_heap_or_rss_bound_proved','runtime_admission')},**FALSE}
 census_ref=retain('stat-census.json',census)
 provenance={'schema':'promotion_v13_source_resolution_observation_v1','recorded_utc':'2032-04-05T06:07:01+00:00','driver':binder['DRIVER'],'outputs':{'configuration.resolved.json':config_ref,'declaration.json':decl_ref,'stat-census.json':census_ref},'selection_exactly_as_returned_by_reviewed_planner':True,'source_and_config_provenance_do_not_select_themselves':True,**{k:False for k in ('concrete_runtime_binding_emitted','complete_phase_budget_admitted','physical_identity_or_current_absence_accepted','generated_history_or_binding_timestamp_emitted')},**FALSE}
 prov_ref=retain('provenance.json',provenance)
 obs_refs=dict(provenance=prov_ref,configuration=config_ref,declaration=decl_ref,stat_census=census_ref,driver_root_source_review=root_ref,independent_source_review=peer_ref)
 observation={'schema':'promotion_v13_initial_selection_root_source_observation_v1','issuer':'root','recorded_utc':'2032-04-05T06:07:02+00:00','source_observation_checked':True,'blocking_findings':[],'checked_files':{r['path']:r['sha256']for r in obs_refs.values()},'input_count':len(pins),'physical_bytes_stat_only':total,'payload_hashes_reverified':False,'runtime_admission':False,**obs_refs,**FALSE}
 obs_ref=retain('root-observation.json',observation)
 jobs=copy.deepcopy(fixed['prefix']['jobs']);leaders=copy.deepcopy(fixed['vectors']['leaders']);controls=copy.deepcopy(fixed['vectors']['required_absent_pids'])
 normalized=[{'path':str(Path(binder['FIXED']['parts']['path']).parent/p['name']),'sha256':p['sha256'],'bytes':p['bytes']}for p in fixed['parts']['parts']]
 binding=copy.deepcopy(fixed['base']);binding.update(recorded_utc='2032-04-05T06:07:08+00:00',input_refs=pins,post_disposition_jobs=jobs,all_known_control_pids=controls,archive_representation={'mode':'parts','whole':copy.deepcopy(fixed['base']['archive_representation']['whole']),'parts':normalized})
 binding_raw=enc(binding);binding_ref=ref(ns['D']+'/boundary-bindings.draft.json',binding_raw);m[binding_ref['path']]=binding_raw
 history={'schema':'persistent_string_promotion_v13_actual_history_metadata_selection_v1','binding':binding_ref,'source_observation':obs_ref,'source_history_support':binder['FIXED']['prefix'],'source_vectors_support':binder['FIXED']['vectors'],'source_peer':binder['FIXED']['prefix_peer'],'jobs':jobs,'leaders':leaders,'leader_count':704,'control_pids':controls,'control_count':68,'post_disposition_sessions':sorted(j['session_id']for j in jobs if j['session_id']is not None),'null_session_retained':True,'prior_eleven_job_fields_preserved':True,'prior_585_leaders_preserved':True,'prefix_source_candidate_and_incomplete_flags_unchanged':True,'checked_metadata_files':{},**{k:False for k in ('root_history_issued','complete_for_future_admission','future_prepared_history_same_hash_as_support_claimed','actual_prepare_executed','selected_payload_contents_read','current_process_absence_observed')},**FALSE}
 history_raw=enc(history);history_ref=ref(ns['D']+'/history-selection.json',history_raw);m[history_ref['path']]=history_raw
 br={'issuer':'root','recorded_utc':'2032-04-05T06:07:03+00:00','source_review_passed':True,'blocking_findings':[],'independent_source_review':ns['FIXED']['binder_peer'],'checked_files':{ns['FIXED']['binder']['path']:ns['FIXED']['binder']['sha256']},**FALSE}
 br_ref=retain('binder-root.json',br)
 params={'schema':'promotion_v13_held_capture_packet_parameters_v1','source_observation':obs_ref,'binding':binding_ref,'selected_history':history_ref,'binding_builder_root_review':br_ref,**FALSE}
 return params,m,pins,total
params,metadata,pins,total=fixture()
files,report=ns['build_packet'](params,metadata)
expected_paths={ns['CAPTURE']+'/'+n for n in ('prepare.py','command-template.json','root-request-template.json','terminal-collection-contract.json','acceptance/confirm-preparation.candidate.py')}|{ns['ACCEPTANCE_CONTRACT']}
ck('exact six held buffers',set(files)==expected_paths and all(type(b)is bytes for b in files.values()))
ck('no runtime authority in returned report',all(report[k]is False for k in ('binding_or_history_generation_called','concrete_sources_placed','actual_runtime_main_called','actual_preparation_accepted',*FALSE)))
ck('returned descriptor hashes every exact buffer',report['files']=={p:ref(p,b)for p,b in sorted(files.items())})
# Independent composition of exact reviewed components, constructed parameters
# and baseline template updates; generated consumers are never executed.
p=copy.deepcopy(known_parameters);p['paths']=copy.deepcopy(proposal);p['dependencies']['physical_selection']=params['binding'];p['physical_selection_count']=len(pins);p['physical_selection_bytes']=total
components={name:static[ns['FIXED'][name]['path']]for name in downstream['COMPONENT_SHA']}
expected_capture,capture_conservation=downstream['build_role']('capture',static[ns['BASELINES']['capture']['path']],components,p)
capture_ref=ref(ns['CAPTURE']+'/prepare.py',expected_capture)
ck('exact pinned downstream capture composition',files[capture_ref['path']]==expected_capture and report['capture_parameters']==p and report['capture_conservation']==capture_conservation)
original={k:json.loads(static[ns['BASELINES'][k]['path']])for k in ('command','request','terminal','acceptance')}
expected=copy.deepcopy(original);cp=proposal['capture'];deps=p['dependencies']
expected['command']['argv'][5:8]=[capture_ref['path'],capture_ref['sha256'],capture_ref['sha256']];expected['command']['root_request_path']=cp['REQUEST']
expected['request'].update(source=capture_ref,binding=params['binding'],materializer=deps['materializer'],materializer_root_source_review=deps['materializer_root_review'],runner_root_source_review={'path':cp['RUNNER_REVIEW'],'sha256':None})
expected['terminal'].update(collection_path=ns['ROOT_LAUNCH']+'/tool-terminal-collection.json',outcome_path=cp['ATTEMPT']+'/outcome.json')
expected['acceptance'].update(future_record_path=ns['ACCEPTANCE'],history_path=cp['DEST']+'/post-disposition-history.json',preparation_result_path=cp['DEST']+'/preparation-result.json',tool_terminal_collection_path=ns['ROOT_LAUNCH']+'/tool-terminal-collection.json')
template_paths={'command':ns['CAPTURE']+'/command-template.json','request':ns['CAPTURE']+'/root-request-template.json','terminal':ns['CAPTURE']+'/terminal-collection-contract.json','acceptance':ns['ACCEPTANCE_CONTRACT']}
for key,path in template_paths.items():ck('independent complete template bytes '+key,files[path]==enc(expected[key]))
ck('unchanged bootstrap and interpreter bytes',expected['command']['argv'][:5]==original['command']['argv'][:5])
ck('all unissued command slots remain null',expected['command']['argv'][-1]is None and all(expected['command'][k]is None for k in ('actual_command_request','actual_root_request','actual_tool_terminal_collection')))
ck('acyclic own root review sha and issuance time remain null',expected['request']['runner_root_source_review']=={'path':cp['RUNNER_REVIEW'],'sha256':None}and expected['request']['issued_utc']is None)
ck('unchanged full11 and all validator fields',expected['terminal']['collection_fields']==original['terminal']['collection_fields']and len(expected['terminal']['collection_fields'])==11 and expected['terminal']['poll_fields']==original['terminal']['poll_fields'])
changed={k for k in original['acceptance']if original['acceptance'][k]!=expected['acceptance'][k]}
ck('exact four acceptance path substitutions',changed=={'future_record_path','history_path','preparation_result_path','tool_terminal_collection_path'})
ck('exact24 acceptance fields unchanged',expected['acceptance']['exact_fields']==original['acceptance']['exact_fields']and len(expected['acceptance']['exact_fields'])==24)
core_params={'schema':'promotion_v13_core_metadata_consumer_parameters_v1','paths':{'root_launch':ns['ROOT_LAUNCH'],'attempt':cp['ATTEMPT'],'capture_source_directory':ns['CAPTURE'],'destination':cp['DEST'],'request':cp['REQUEST'],'binding':params['binding']['path'],'selected_history':params['selected_history']['path'],'acceptance_contract':ns['ACCEPTANCE_CONTRACT'],'acceptance_output':ns['ACCEPTANCE']},'descriptors':{'capture_source':capture_ref,'command_template':ref(template_paths['command'],enc(expected['command'])),'terminal_contract':ref(template_paths['terminal'],enc(expected['terminal'])),'binding':params['binding'],'selected_history':params['selected_history'],'acceptance_contract':ref(template_paths['acceptance'],enc(expected['acceptance']))},'input_count':len(pins),'input_bytes':total,**FALSE}
core_meta={**metadata,capture_ref['path']:expected_capture,**{path:enc(expected[k])for k,path in template_paths.items()}}
expected_confirmer,core_conservation=core2['build_consumer']('preparation',static[ns['BASELINES']['confirmer']['path']],static[ns['FIXED']['core2_fragment']['path']],core_params,core_meta)
ck('exact reviewed core2 composition',files[ns['CAPTURE']+'/acceptance/confirm-preparation.candidate.py']==expected_confirmer and report['acceptance_parameters']==core_params and report['acceptance_conservation']==core_conservation)
for source in (expected_capture,expected_confirmer):ast.parse(source)
ck('held source Python only parsed',True)
ck('deterministic outputs and metadata',files==ns['build_packet'](params,metadata)[0])
# No output source/template contains the future confirmer hash; it is a terminal
# stage of this source DAG, not a source of its own input hashes.
confirmer_sha=hashlib.sha256(expected_confirmer).hexdigest().encode()
ck('confirmer is not a reverse dependency',all(confirmer_sha not in b for path,b in files.items()if path.endswith(('prepare.py','command-template.json','root-request-template.json','terminal-collection-contract.json'))))
for key in ('source_observation','binding','selected_history','binding_builder_root_review'):
 bad=copy.deepcopy(params);bad[key]=None
 refuse('pending '+key,lambda:ns['build_packet'](bad,metadata))
for key in FALSE:
 bad=copy.deepcopy(params);bad[key]=True
 refuse('positive authority '+key,lambda:ns['build_packet'](bad,metadata))
for key in ('binder','downstream','core2','compact_builder','compact_fragment','retained_summary','integration_fragments'):
 bad=dict(metadata);bad[ns['FIXED'][key]['path']]+=b' '
 refuse('fixed component bytes changed '+key,lambda:ns['build_packet'](params,bad))
for key in ns['BASELINES']:
 bad=dict(metadata);bad[ns['BASELINES'][key]['path']]+=b' '
 refuse('baseline bytes changed '+key,lambda:ns['build_packet'](params,bad))
def mutated_record(key,edit):
 p=copy.deepcopy(params);m=dict(metadata);r=p[key];v=json.loads(m[r['path']]);edit(v);b=enc(v);r['sha256']=hashlib.sha256(b).hexdigest();m[r['path']]=b;return p,m
for label,edit in [('missing issuer',lambda d:d.pop('issuer')),('wrong peer',lambda d:d['independent_source_review'].update(sha256='0'*64)),('missing source',lambda d:d['checked_files'].clear()),('future review timestamp',lambda d:d.update(recorded_utc='2033-01-01T00:00:00+00:00')),('execution authority',lambda d:d.update(execution_authorization=True))]:
 p,m=mutated_record('binding_builder_root_review',edit)
 refuse('rehashed binder root '+label,lambda:ns['build_packet'](p,m))
for label,edit in [('leader loss',lambda d:d['leaders'].pop()),('control reorder',lambda d:d['control_pids'].reverse()),('history issued',lambda d:d.update(root_history_issued=True)),('wrong support',lambda d:d['source_peer'].update(sha256='0'*64)),('future history equivalence claim',lambda d:d.update(future_prepared_history_same_hash_as_support_claimed=True)),('null job loss',lambda d:d['jobs'][3].update(session_id=1))]:
 p,m=mutated_record('selected_history',edit)
 refuse('rehashed companion '+label,lambda:ns['build_packet'](p,m))
for label,edit in [('drop input',lambda d:d['input_refs'].pop(next(iter(d['input_refs'])))),('added field',lambda d:d.update(unreviewed=True)),('changed old field',lambda d:d.update(verification_session=1)),('old timestamp',lambda d:d.update(recorded_utc='2020-01-01T00:00:00+00:00')),('whole archive change',lambda d:d['archive_representation']['whole'].update(sha256='0'*64))]:
 p,m=mutated_record('binding',edit)
 refuse('rehashed binding '+label,lambda:ns['build_packet'](p,m))
for r in (runtime_refs['materializer'],runtime_refs['materializer_root_review'],downstream['SUMMARY_SOURCE'],downstream['POLICY']):
 p,m,_,_=fixture(omit=r['path'])
 refuse('required selected runtime control omitted '+r['path'],lambda:ns['build_packet'](p,m))
for value in (b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":1e999}',b'{"x":-1e999}'):refuse('strict JSON '+value.decode(),lambda:ns['strict'](value))
ck('same rejects bool versus int',not ns['same'](True,1))
for n in ast.walk(ast.parse(raw)):
 if isinstance(n,ast.Call):
  if isinstance(n.func,ast.Name):ck('no operational direct call '+n.func.id,n.func.id not in ('open','main','build_records'))
  if isinstance(n.func,ast.Attribute):ck('no operational method '+n.func.attr,n.func.attr not in ('open','read_bytes','read_text','write','write_bytes','write_text','stat','lstat','main','build_records','create_owner','make_provider','now'))
ck('no actual main definition',not any(isinstance(n,ast.FunctionDef)and n.name=='main'for n in ast.parse(raw).body))
read(Path(__file__))
record={'schema':'promotion_v13_held_capture_packet_independent_source_review_v1','reviewer':'/root/control_adapters','source_author':'/root/selection_resolution','source_review_passed':True,'blocking_findings':[],'check_count':len(checks),'checks':checks,'source':ref(A/'build.py',raw),'checked_files':dict(sorted(checked.items())),'author_manifest':{'path':str(A/'manifest.json'),'sha256':checked[str(A/'manifest.json')]},'author_freeze':{'path':str(A/'freeze.json'),'sha256':checked[str(A/'freeze.json')]},'own_fictional_selection_count':len(pins),'own_fictional_fixture_authoring':'All observation/config/census/review/binding/history objects constructed here independently; no author fixture execution and no binder.build_records call. Fixed historical source metadata only.','six_held_buffer_composition_checked':True,'exact_loader_full11_and24field_contract_preserved':True,'late_review_hash_and_issuance_nulls_preserved':True,'actual_production_parameters_used':False,'actual_binding_generated':False,'operational_sources_placed':False,'operational_consumers_executed':False,'payload_or_provider_operations_performed':False,'runtime_admission':False,**FALSE}
with(H/'review.json').open('x')as f:json.dump(record,f,sort_keys=True,indent=2);f.write('\n')
print(json.dumps({'source_review_passed':True,'checks':len(checks),'checked_files':len(checked),'own_fictional_selection_count':len(pins),'review_sha256':hashlib.sha256((H/'review.json').read_bytes()).hexdigest(),'operational_sources_placed':False,'full_port_complete':False},sort_keys=True))
