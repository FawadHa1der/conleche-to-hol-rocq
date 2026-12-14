"""Staged source fixtures only. No production boundary/writer sources are written."""
import ast,copy,hashlib,json
from pathlib import Path
H=Path(__file__).parent;SOURCE=H/'build.draft02.py';source=SOURCE.read_bytes()
assert hashlib.sha256(source).hexdigest()=='94992ab45e7ee89abb1a6e048ae742625edb9df2ae19f8971a85a1e97e8a44da'
ns={'__name__':'_boundary_writer_fixture','__file__':str(SOURCE)};exec(compile(source,str(SOURCE),'exec'),ns)
checks=[]
def yes(value,label):
 assert value,label;checks.append(label)
def no(call,label):
 try:call()
 except (ValueError,KeyError,TypeError,AssertionError):checks.append(label)
 else:raise AssertionError('accepted '+label)
def put(metadata,path,value):
 b=(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n').encode();r={'path':str(path),'sha256':hashlib.sha256(b).hexdigest()};metadata[r['path']]=b;return r
# Reuse only the frozen capture fixture's setup, stopping before build_packet
# or any output/report-writing code. All observation/root records are fictional.
fixture_path=Path(ns['D'])/'capture-packet-source-v1/test_build.py';fixture_source=fixture_path.read_text();marker="\nfiles,report=ns['build_packet'](parameters,metadata)"
assert fixture_source.count(marker)==1
fixture={'__name__':'_explicit_source_fixture','__file__':str(fixture_path)}
exec(compile(fixture_source.split(marker)[0],str(fixture_path)+'#setup-only','exec'),fixture)
metadata=fixture['metadata'];capture=fixture['ns'];prior=fixture['fixture'];binder=prior['ns']
for value in [*ns['FIXED'].values(),*ns['BASELINES'].values()]:
 b=Path(value['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==value['sha256'];metadata[value['path']]=b
context=json.loads(metadata[ns['FIXED']['old_context']['path']])
ancestry=context['required_root_driver_clearance_context_pins']
# Preserve exact ancestral hash declarations while explicitly inventing 1-byte
# fixture census lengths for newly added ancestry rows. No actual leaf stat or
# content read is performed for this deliberately fictional selected map.
pins=copy.deepcopy(prior['pins']);rows=copy.deepcopy(prior['rows'])
for q,h in ancestry.items():
 assert q not in pins or pins[q]==h
 if q not in pins:pins[q]=h;rows[q]={'declared_sha256':h,'size':1,'lstat_snapshot':{'size':1}}
decl=copy.deepcopy(prior['decl']);decl.update(input_refs=dict(sorted(pins.items())),file_count=len(pins))
census=copy.deepcopy(prior['census']);total=largest=envelope=0
for q in sorted(pins):
 size=rows[q]['size'];envelope=max(envelope,total+2*size);total+=size;largest=max(largest,size)
census.update(rows=rows,file_count=len(pins),physical_bytes=total,largest_leaf_bytes=largest,sorted_first_pass_chunks_plus_join_raw_upper_envelope_bytes=envelope)
decl_ref=put(metadata,prior['decl_ref']['path'],decl);census_ref=put(metadata,prior['census_ref']['path'],census)
provenance=copy.deepcopy(prior['provenance']);provenance['outputs']['declaration.json']=decl_ref;provenance['outputs']['stat-census.json']=census_ref
provenance_ref=put(metadata,prior['provenance_ref']['path'],provenance)
obs=copy.deepcopy(prior['obs']);obs.update(declaration=decl_ref,stat_census=census_ref,provenance=provenance_ref,input_count=len(pins),physical_bytes_stat_only=total)
for r in [decl_ref,census_ref,provenance_ref]:obs['checked_files'][r['path']]=r['sha256']
obs_ref=put(metadata,prior['obs_ref']['path'],obs)
binding_parameters=copy.deepcopy(prior['parameters']);binding_parameters['source_observation']=obs_ref
binding_raw,history_raw,_=binder['build_records'](binding_parameters,metadata)
binding_ref=capture['ref'](ns['D']+'/boundary-bindings.draft.json',binding_raw);history_ref=capture['ref'](ns['D']+'/history-selection.json',history_raw)
metadata[binding_ref['path']]=binding_raw;metadata[history_ref['path']]=history_raw
capture_parameters=copy.deepcopy(fixture['parameters']);capture_parameters.update(source_observation=obs_ref,binding=binding_ref,selected_history=history_ref)
capture_files,capture_report=capture['build_packet'](capture_parameters,metadata)
metadata.update(capture_files)
F=H/'FICTIONAL_METADATA_NOT_WRITTEN'
capture_parameter_ref=put(metadata,F/'capture-parameters.json',capture_parameters)
generation={'schema':'promotion_v13_root_capture_packet_source_generation_v1','issuer':'root','source':ns['FIXED']['capture_packet'],'root_source_review':ns['FIXED']['capture_packet_root'],'independent_source_review':ns['FIXED']['capture_packet_peer'],'six_source_and_inert_template_files_written':True,'late_root_review_hash_and_issuance_still_null':True,'runtime_admission':False,'operational_request_or_acceptance_issued':False,'preparation_or_provider_or_runtime_main_called':False,'parameters':{**capture_parameter_ref,'bytes':len(metadata[capture_parameter_ref['path']])},'outputs':{q:{'path':q,'sha256':hashlib.sha256(raw).hexdigest(),'bytes':len(raw)}for q,raw in capture_files.items()},**ns['FALSE']}
generation_ref=put(metadata,F/'capture-generation.json',generation)
paths=capture_report['capture_parameters']['paths']
capture_root={'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':{q:hashlib.sha256(raw).hexdigest()for q,raw in capture_files.items()},**ns['FALSE']}
known=json.loads(metadata[capture['FIXED']['known_parameters']['path']]);downstream=ns['module'](metadata[capture['FIXED']['downstream']['path']],capture['FIXED']['downstream']['path'])
runtime_dependencies={v['path']:v['sha256']for v in (known['dependencies']['materializer'],known['dependencies']['materializer_root_review'],downstream['SUMMARY_SOURCE'],downstream['POLICY'])}
capture_root['checked_files'].update(runtime_dependencies)
capture_root_ref=put(metadata,paths['capture']['RUNNER_REVIEW'],capture_root)
# Read only exact code/source-metadata needed by the wrappers, never the selected
# ancestry leaf declarations themselves.
guard=json.loads(metadata[ns['FIXED']['guard_template']['path']])
for value in [guard['guard'],guard['outer']]:
 b=Path(value['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==value['sha256'];metadata[value['path']]=b
implementation=json.loads(metadata[ns['FIXED']['old_implementation']['path']])
old_sources,_=ns['source_tables'](metadata[ns['BASELINES']['boundary']['path']])
for value in [*old_sources.values(),*({'path':q,'sha256':h}for q,h in implementation['bootstrap_sources'].items())]:
 b=Path(value['path']).read_bytes();assert hashlib.sha256(b).hexdigest()==value['sha256'];metadata[value['path']]=b
writer_parameters={**capture_parameters,'schema':'promotion_v13_held_writer_packet_parameters_v1'}
writer_files,writer_report=ns['build_writer'](writer_parameters,metadata)
writer_root={'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':{q:hashlib.sha256(raw).hexdigest()for q,raw in writer_files.items()},**ns['FALSE']}
writer_root['checked_files'].update(runtime_dependencies)
writer_root_ref=put(metadata,paths['writer']['ROOT_REVIEW'],writer_root)
boundary_parameters={**writer_parameters,'schema':'promotion_v13_held_boundary_packet_parameters_v1','capture_generation':generation_ref,'capture_root_review':capture_root_ref,'writer_root_review':writer_root_ref,'boundary_reviewer':'explicit_fictional_boundary_peer'}
boundary_files,boundary_report=ns['build_boundary'](boundary_parameters,metadata)
old_source=(H/'build.py').read_bytes();assert hashlib.sha256(old_source).hexdigest()=='599fac4bf9202f41d0cd1a05e41ce735b94665e508892b60073277b0ba9efa02'
old=ns['module'](old_source,str(H/'build.py'))
yes(old['build_boundary'](boundary_parameters,metadata)[0]==boundary_files,'selected02 preserves valid complete-root held boundary bytes')
yes(old['build_writer'](writer_parameters,metadata)[0]==writer_files,'selected02 preserves held writer bytes')
yes(len(capture_root['checked_files'])==10 and len(writer_root['checked_files'])==9,'full capture ten-map and writer nine-map source roots')
for role,record,parameter in [('capture',capture_root,'capture_root_review'),('writer',writer_root,'writer_root_review')]:
 for missing in runtime_dependencies:
  mutated=copy.deepcopy(record);del mutated['checked_files'][missing]
  fictional=dict(metadata);replacement=put(fictional,boundary_parameters[parameter]['path'],mutated);bp=copy.deepcopy(boundary_parameters);bp[parameter]=replacement
  yes(len(old['build_boundary'](bp,fictional)[0])==4,'retained01 accepts fictional '+role+' omitted '+missing)
  no(lambda bp=bp,fictional=fictional:ns['build_boundary'](bp,fictional),'selected02 refuses rehashed '+role+' omitted '+missing)
yes(len(writer_files)==5 and len(boundary_files)==4,'staged five writer and four boundary held buffers')
for result in (writer_report,boundary_report):
 for key in ['concrete_sources_placed','actual_runtime_main_called','final_context_authority_issued',*ns['FALSE']]:yes(result[key]is False,'no operational authority '+key)
yes(writer_files==ns['build_writer'](writer_parameters,metadata)[0],'deterministic writer source buffers')
yes(boundary_files==ns['build_boundary'](boundary_parameters,metadata)[0],'deterministic boundary source buffers')
writer_code=writer_files[paths['writer']['SELF']];boundary_code=boundary_files[paths['boundary']['SELF']]
ast.parse(writer_code);ast.parse(boundary_code);checks.append('held Python sources parse without execution')
new_sources,new_required=ns['source_tables'](boundary_code)
yes(len(new_sources)==13 and len(boundary_report['required_runtime_implementation_pins'])==17,'SELF plus13SOURCES plus3BOOTSTRAP')
yes(all(new_required.get(q)==h for q,h in ancestry.items()),'all251 ancestral controls present in runtime map')
old_required=ns['source_tables'](metadata[ns['BASELINES']['boundary']['path']])[1]
yes(all(new_required.get(q)==h for q,h in old_required.items()),'all four original required controls remain')
for name in set(old_sources)-set(boundary_report['source_parameters']['boundary_sources']):
 yes(new_sources[name]==old_sources[name],'unchanged source role '+name)
yes(set(boundary_report['current_source_clearance_roles'])==set(boundary_report['old_source_clearance_roles']),'all seven baseline source-clearance roles traced')
yes(boundary_report['current_source_clearance_roles']['post_root']is None,'unresolved current post review not cleared')
yes(boundary_report['later_context_finalization_required']=={'writer_post_root_source_review':None,'writer_issuer_root_source_review':None}and boundary_report['later_context_finalization_is_mandatory_before_authority_issuance']is True,'post/issuer finalization explicitly pending')
yes(boundary_report['inherited_bootstrap_pins']==implementation['bootstrap_sources'],'three bootstrap source pins unchanged')
for role,files in [('writer',writer_files),('boundary',boundary_files)]:
 directory=str(Path(paths[role]['SELF']).parent)
 command=json.loads(files[directory+'/command-template.json']);old=json.loads(metadata[ns['BASELINES'][role+'_command']['path']])
 yes(command['argv'][:5]==old['argv'][:5]and command['argv'][-1]is None,'unchanged '+role+' loader and late hash NULL')
 yes(command['argv'][5:8]==[paths[role]['SELF'],hashlib.sha256(files[paths[role]['SELF']]).hexdigest(),hashlib.sha256(files[paths[role]['SELF']]).hexdigest()],'exact '+role+' source handoff')
 terminal=json.loads(files[directory+'/terminal-collection-contract.json']);old=json.loads(metadata[ns['BASELINES'][role+'_terminal']['path']])
 yes(all(terminal[k]==old[k]for k in old.keys()-{'collection_path','outcome_path'}),'all '+role+' terminal fields except paths unchanged')
 yes(len(terminal['collection_fields'])==11,'full11 '+role+' collection')
writer_dir=str(Path(paths['writer']['SELF']).parent);boundary_dir=paths['boundary']['HERE']
request=json.loads(writer_files[writer_dir+'/root-request-template.json']);old_request=json.loads(metadata[ns['BASELINES']['writer_request']['path']])
yes(len(request)==15 and all(request[k]==old_request[k]for k in request.keys()-{'source'}),'15field writer request only source delta')
yes(writer_files[writer_dir+'/guard-command-template.json']==metadata[ns['FIXED']['guard_template']['path']],'exact root-reviewed V13 guard template bytes')
capsule=json.loads(boundary_files[boundary_dir+'/capsule-template.json']);descriptors={k:v for k,v in capsule.items()if type(v)is dict and set(v)=={'path','sha256'}}
yes(len(capsule)==20 and len(descriptors)==11 and sum(v['sha256']is None for v in descriptors.values())==9,'capsule exact2fixed plus9NULL')
yes(capsule['original_binding']==binding_ref and capsule['source']==boundary_report['source'],'capsule only two concrete descriptors exact')
yes(capsule['recorded_utc']is None and capsule['input_refs']=={}and capsule['actual_review_authorized']is False,'capsule remains unissued')
yes(capsule['root_source_review']['sha256']is None,'no boundary root-review hash selfcycle')
yes(capsule['scan_activation']['path']==ns['C']+'/persistent-string-promotion-final-absence-root-disposition-v8.json'and capsule['scan_raw']['path']==ns['E']+'/persistent-string-promotion-final-absence-v8/raw-scan.json','fresh scan generations retargeted')
yes(not F.exists(),'fictional metadata buffers not written')
for role,params,func in [('writer',writer_parameters,ns['build_writer']),('boundary',boundary_parameters,ns['build_boundary'])]:
 for key in ['binding','source_observation','binding_builder_root_review']:
  bad=copy.deepcopy(params);bad[key]=None
  no(lambda bad=bad,func=func:func(bad,metadata),'missing '+role+' '+key)
for key in ['capture_generation','capture_root_review','writer_root_review']:
 bad=copy.deepcopy(boundary_parameters);bad[key]=None
 no(lambda bad=bad:ns['build_boundary'](bad,metadata),'missing boundary '+key)
for key in ['old_context','collector','scan_template','guard_template']:
 bad=dict(metadata);bad[ns['FIXED'][key]['path']]+=b' '
 no(lambda bad=bad:ns['build_boundary'](boundary_parameters,bad),'changed fixed control '+key)
# Rehash explicit root metadata to distinguish source-precondition refusals from
# mere byte tampering. Still entirely fictional root records.
changed=copy.deepcopy(writer_root);changed['checked_files'][paths['boundary']['SELF']]='0'*64
bad=dict(metadata);rr=put(bad,paths['writer']['ROOT_REVIEW'],changed);bp=copy.deepcopy(boundary_parameters);bp['writer_root_review']=rr
no(lambda:ns['build_boundary'](bp,bad),'future boundary source self-hash cycle refused')
changed=copy.deepcopy(capture_root);changed['blocking_findings']=['fictional block']
bad=dict(metadata);rr=put(bad,paths['capture']['RUNNER_REVIEW'],changed);bp=copy.deepcopy(boundary_parameters);bp['capture_root_review']=rr
no(lambda:ns['build_boundary'](bp,bad),'positive capture review with blocker refused')
changed=copy.deepcopy(writer_root);changed['checked_files'].pop(next(iter(changed['checked_files'])))
bad=dict(metadata);rr=put(bad,paths['writer']['ROOT_REVIEW'],changed);bp=copy.deepcopy(boundary_parameters);bp['writer_root_review']=rr
no(lambda:ns['build_boundary'](bp,bad),'incomplete writer reviewed output map refused')
changed=copy.deepcopy(generation);next(iter(changed['outputs'].values()))['bytes']+=1
bad=dict(metadata);rr=put(bad,F/'capture-generation-mutated.json',changed);bp=copy.deepcopy(boundary_parameters);bp['capture_generation']=rr
no(lambda:ns['build_boundary'](bp,bad),'capture source length mismatch refused')
for node in ast.walk(ast.parse(source)):
 if isinstance(node,ast.Call)and isinstance(node.func,ast.Attribute):yes(node.func.attr not in ('read_bytes','read_text','open','write','stat','lstat','main','now','create_owner','make_provider'),'no runtime/IO attribute '+node.func.attr)
 if isinstance(node,ast.Call)and isinstance(node.func,ast.Name):yes(node.func.id not in ('open','main'),'no runtime/IO builtin '+node.func.id)
result={'schema':'promotion_v13_boundary_writer_packet_author_checks_v1','source':{'path':str(SOURCE),'sha256':hashlib.sha256(source).hexdigest()},'check_count':len(checks),'checks':checks,'fictional_selected_count':len(pins),'ancestral_fixture_new_rows_have_invented_one_byte_lengths':True,'actual_selected_leaf_stats_or_hashes_observed':False,'actual_root_observation_used':False,'held_buffers_written':False,'runtime_entrypoints_called':False,'writer_source':writer_report['source'],'boundary_source':boundary_report['source'],**ns['FALSE']}
with (H/'source-checks-v2.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'check_count':len(checks),'fictional_selected_count':len(pins),'held_buffers_written':False,'full_port_complete':False},sort_keys=True))
