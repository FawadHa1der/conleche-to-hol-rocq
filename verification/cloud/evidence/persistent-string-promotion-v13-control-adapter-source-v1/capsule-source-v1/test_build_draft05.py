"""Source-only fictional tests; no operational consumer or filesystem payload called."""
import ast,copy,hashlib,json
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
H=E/'persistent-string-promotion-v13-control-adapter-source-v1/capsule-source-v1'
checks=[];reads={}
def ck(value,label):
 assert value,label;checks.append(label)
def sha(b):return hashlib.sha256(b).hexdigest()
def enc(d):return(json.dumps(d,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def source(p):
 b=p.read_bytes();ck(len(b)<=16*2**20,'bounded source '+p.name);reads[str(p)]=sha(b);return b
builder_raw=source(H/'build.draft05.py');fragment=source(H/'extra_closure.py')
ns={'__name__':'_held_boundary_source_builder','__file__':str(H/'build.draft05.py')};exec(compile(builder_raw,str(H/'build.draft05.py'),'exec'),ns)
metadata={};proposal=source(Path(ns['PROPOSAL']['path']));metadata[ns['PROPOSAL']['path']]=proposal
proposed=json.loads(proposal)['paths'];P='persistent-string-promotion-'
paths={'source_directory':proposed['boundary']['HERE'],'root_launch_directory':str(PurePosixPath(proposed['writer']['BOUNDARY_COLLECTION']).parent),'binding':proposed['capture']['BINDING'],'preparation_result':proposed['capture']['DEST']+'/preparation-result.json','capture_actual_acceptance':proposed['boundary']['ROOT_PREPARATION_ACCEPTANCE'],'absence_actual_acceptance':str(C/'FICTIONAL_ABSENCE_ACCEPTANCE_NOT_CREATED.json'),'boundary_source_root_review':proposed['boundary']['ROOT_REVIEW'],'capture_source_root_review':proposed['capture']['RUNNER_REVIEW'],'absence_source_root_review':str(C/(P+'final-absence-root-source-review-v7.json')),'writer_source_root_review':proposed['writer']['ROOT_REVIEW'],'preparation_root_launch_directory':str(E/'FICTIONAL_CAPTURE_ROOT_LAUNCH_NOT_CREATED'),'absence_root_launch_directory':str(E/(P+'final-absence-root-launch-v8')),'capsule':proposed['boundary']['CAPSULE'],'boundary_output':proposed['boundary']['OUT'],'writer_output':proposed['writer']['ATTEMPT'],'writer_request':proposed['writer']['REQUEST'],'boundary_acceptance':proposed['writer']['BOUNDARY_ACCEPTANCE'],'gate':proposed['boundary']['GATE']}
def put(path,obj):
 b=obj if type(obj)is bytes else enc(obj);metadata[path]=b;return {'path':path,'sha256':sha(b)}
zero='0'*64;leaf=str(E/'FICTIONAL_ORIGINAL_PHYSICAL_LEAF_NOT_CREATED')
binding={'schema':'persistent_string_promotion_v8_boundary_bindings_v1','input_refs':{leaf:zero},'proof_acceptance':False,'full_port_complete':False}
refs={'binding':put(paths['binding'],binding)}
history={'path':proposed['capture']['DEST']+'/post-disposition-history.json','sha256':sha(b'fictional history bytes')}
prepared={'schema':'persistent_string_promotion_v13_boundary_preparation_v1','history_ref':history,'complete_input_refs':{**binding['input_refs'],history['path']:history['sha256']},'proof_acceptance':False,'full_port_complete':False}
refs['preparation_result']=put(paths['preparation_result'],prepared)
boundary_source={'path':paths['source_directory']+'/review.py','sha256':sha(b'fictional boundary source')}
for role in ('boundary_source_root_review','capture_source_root_review','absence_source_root_review','writer_source_root_review'):
 refs[role]=put(paths[role],{'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':{boundary_source['path']:boundary_source['sha256']},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False})
capture_collection={'path':paths['preparation_root_launch_directory']+'/tool-terminal-collection.json','sha256':sha(b'fictional capture collection')}
scan_collection={'path':paths['absence_root_launch_directory']+'/tool-terminal-collection.json','sha256':sha(b'fictional absence collection')}
absence={'path':str(E/(P+'final-absence-v8/root-one-shot-absence.json')),'sha256':sha(b'fictional absence')}
capture_checked={refs['preparation_result']['path']:refs['preparation_result']['sha256'],capture_collection['path']:capture_collection['sha256'],proposed['capture']['ATTEMPT']+'/outcome.json':sha(b'fictional preparation outcome')}
collector_contract_raw=source(Path(ns['COLLECTOR_CONTRACT']['path']));metadata[ns['COLLECTOR_CONTRACT']['path']]=collector_contract_raw;collector_contract=json.loads(collector_contract_raw)
scan_out=str(PurePosixPath(collector_contract['outcome_path']).parent)
scan_checked={scan_collection['path']:scan_collection['sha256'],absence['path']:absence['sha256'],collector_contract['root_activation_path']:sha(b'fictional scan activation'),collector_contract['outcome_path']:sha(b'fictional scan outcome'),scan_out+'/raw-scan.json':sha(b'fictional scan raw')}
refs['capture_actual_acceptance']=put(paths['capture_actual_acceptance'],{'issuer':'root','schema':'persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2','actual_full_preparation_accepted':True,'checked_files':capture_checked,'preparation_result':refs['preparation_result'],'tool_terminal_collection':capture_collection,'proof_acceptance':False,'full_port_complete':False})
refs['absence_actual_acceptance']=put(paths['absence_actual_acceptance'],{'issuer':'root','schema':'persistent_string_promotion_final_absence_root_actual_terminal_review_v1','full_actual_collection_verified':True,'checked_files':scan_checked,'tool_terminal_collection':scan_collection,'final_absence':absence,'proof_acceptance':False,'full_port_complete':False})
oldH=E/(P+'final-boundary-review-source-v6')
metadata[str(oldH/'capsule-template.json')]=source(oldH/'capsule-template.json');capsule=json.loads(metadata[str(oldH/'capsule-template.json')])
ck({k for k,v in capsule.items()if type(v)is dict and v.get('sha256','not-null')is None}==set(ns['NULL_CAPSULE_FIELDS']),'real frozen baseline exact nine NULL slots')
capsule.update(source=boundary_source,original_binding=refs['binding'])
null_paths={'root_source_review':paths['boundary_source_root_review'],'original_preparation':paths['preparation_result'],'preparation_collection':capture_collection['path'],'preparation_outcome':proposed['capture']['ATTEMPT']+'/outcome.json','scan_activation':collector_contract['root_activation_path'],'scan_collection':scan_collection['path'],'scan_outcome':collector_contract['outcome_path'],'scan_raw':scan_out+'/raw-scan.json','final_absence':absence['path']}
for name,where in null_paths.items():capsule[name]={'path':where,'sha256':None}
refs['capsule_template']=put(paths['source_directory']+'/capsule-template.json',capsule)
metadata[str(oldH/'command-template.json')]=source(oldH/'command-template.json');command=json.loads(metadata[str(oldH/'command-template.json')]);command['argv'][5:8]=[boundary_source['path'],boundary_source['sha256'],boundary_source['sha256']];command['capsule_path']=paths['capsule']
refs['command_template']=put(paths['source_directory']+'/command-template.json',command)
metadata[str(oldH/'terminal-collection-contract.json')]=source(oldH/'terminal-collection-contract.json');terminal=json.loads(metadata[str(oldH/'terminal-collection-contract.json')]);terminal['collection_path']=paths['root_launch_directory']+'/tool-terminal-collection.json';terminal['outcome_path']=paths['boundary_output']+'/outcome.json'
refs['terminal_contract']=put(paths['source_directory']+'/terminal-collection-contract.json',terminal)
boundary_root=json.loads(metadata[refs['boundary_source_root_review']['path']])
for name in ('capsule_template','command_template','terminal_contract'):boundary_root['checked_files'][refs[name]['path']]=refs[name]['sha256']
refs['boundary_source_root_review']=put(paths['boundary_source_root_review'],boundary_root)
ck(capsule['root_source_review']['sha256']is None and refs['boundary_source_root_review']['sha256']!=refs['capsule_template']['sha256'],'boundary review hashes template without reverse root hash cycle')
direct=put(str(E/'FICTIONAL_EXTRA_SOURCE_NOT_CREATED.py'),b'# fictional extra source\n')
extra_leaf=str(E/'FICTIONAL_EXTRA_MAP_LEAF_NOT_CREATED.py')
map_doc={'source_review_passed':True,'blocking_findings':[],'checked_files':{extra_leaf:sha(b'fictional map leaf')},'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
map_ref=put(str(C/'FICTIONAL_EXTRA_REVIEW_NOT_CREATED.json'),map_doc)
authority={'role':'fictional_extra_review','descriptor':map_ref,'field':'checked_files','required_pass_field':'source_review_passed','declared_count':1}
parameters={'schema':'promotion_v13_boundary_control_parameters_v1','paths':paths,'descriptors':refs,'extra_control_refs':[direct],'extra_review_maps':[authority],'expected_u_files':20,'expected_u_bytes':1000000,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
baselines={role:source(Path(ref['path']))for role,ref in ns['BASELINES'].items()}
candidates={};reports={}
for role in baselines:
 candidate,report=ns['transform'](role,baselines[role],parameters,metadata,fragment);candidates[role]=candidate;reports[role]=report
 ck(report['all_original_helper_bytes_unchanged'],'original '+role+' helper bytes')
 ck(report['runtime_controls_created']is False and report['runtime_admission']is False,'held '+role+' authority')
 ck(report['same_two_bounded_direct_directories'],'bounded nonrecursive directory census '+role)
 ck('128*2**20' in candidate.decode() if role=='confirmer'else 'EXPECTED_U_BYTES' in candidate.decode(),'specific role conservation '+role)
issuer_text=candidates['issuer'].decode();ck(issuer_text.index('validate_expanded_closure()\ntotal=0;sizes={}')>issuer_text.index("assert not any(p==q or p.startswith(q+'/')for p in pins for q in excluded)"),'whole-map closure validation after all template and control reads')
ck("v=template[k];raw=read(v['path'],v['sha256']);template[k]=ref(v['path'])"in candidates['issuer'].decode(),'original late NULL read/add/fill loop byte-identical')
ck("assert template['root_source_review']==ref(reviewp) and template['original_preparation']==accepted['preparation_result']"in candidates['issuer'].decode(),'original late source/preparation hash joins byte-identical')
ck(reports['confirmer']['literal_occurrences']==7,'confirmer exact seven literal substitutions')
ck(reports['issuer']['literal_occurrences']==32,'issuer exact32 literal substitutions')
def reject(label,edit):
 p=copy.deepcopy(parameters);m=dict(metadata);edit(p,m)
 try:ns['transform']('issuer',baselines['issuer'],p,m,fragment)
 except(ValueError,AssertionError,KeyError,TypeError):checks.append(label+' rejected')
 else:raise AssertionError(label+' unexpectedly accepted')
def alter_record(p,m,key,change):
 ref=p['descriptors'][key];doc=json.loads(m[ref['path']]);change(doc);b=enc(doc);m[ref['path']]=b;ref['sha256']=sha(b)
for role in ('capture_actual_acceptance','absence_actual_acceptance','boundary_source_root_review','capture_source_root_review','absence_source_root_review','writer_source_root_review'):
 reject('missing explicit root '+role,lambda p,m,role=role:alter_record(p,m,role,lambda d:d.pop('issuer')))
reject('changed command bootstrap',lambda p,m:alter_record(p,m,'command_template',lambda d:d['argv'].__setitem__(4,'pass')))
reject('changed terminal collection fields',lambda p,m:alter_record(p,m,'terminal_contract',lambda d:d['collection_fields'].__setitem__(0,'changed')))
reject('preissued capsule map',lambda p,m:alter_record(p,m,'capsule_template',lambda d:d.__setitem__('input_refs',{leaf:zero})))
reject('preissued capsule time',lambda p,m:alter_record(p,m,'capsule_template',lambda d:d.__setitem__('recorded_utc','2026-12-11T00:00:00+00:00')))
for slot in ('scan_raw','scan_activation','scan_outcome','preparation_outcome'):
 reject('late template own-root-launch cycle '+slot,lambda p,m,slot=slot:alter_record(p,m,'capsule_template',lambda d:d[slot].__setitem__('path',paths['root_launch_directory']+'/FORBIDDEN_LATE.json')))
for role in ('boundary_source_root_review','capture_source_root_review','absence_source_root_review','writer_source_root_review'):
 reject('fixed source review execution authority '+role,lambda p,m,role=role:alter_record(p,m,role,lambda d:d.__setitem__('execution_authorization',True)))
for slot in ns['NULL_CAPSULE_FIELDS']:
 reject('prefilled forbidden late SHA '+slot,lambda p,m,slot=slot:alter_record(p,m,'capsule_template',lambda d:d[slot].__setitem__('sha256',p['descriptors']['boundary_source_root_review']['sha256'])))
reject('fixed binding SHA cannot be NULL',lambda p,m:alter_record(p,m,'capsule_template',lambda d:d['original_binding'].__setitem__('sha256',None)))
reject('fixed source SHA cannot be NULL',lambda p,m:alter_record(p,m,'capsule_template',lambda d:d['source'].__setitem__('sha256',None)))
reject('unknown NULL slot',lambda p,m:alter_record(p,m,'capsule_template',lambda d:d.__setitem__('unknown_slot',{'path':leaf,'sha256':None})))
reject('omitted NULL slot',lambda p,m:alter_record(p,m,'capsule_template',lambda d:d.pop('scan_raw')))
reject('accepted scan missing raw pin',lambda p,m:alter_record(p,m,'absence_actual_acceptance',lambda d:d['checked_files'].pop(scan_out+'/raw-scan.json')))
reject('accepted capture missing outcome pin',lambda p,m:alter_record(p,m,'capture_actual_acceptance',lambda d:d['checked_files'].pop(proposed['capture']['ATTEMPT']+'/outcome.json')))
reject('unresolved descriptor',lambda p,m:p['descriptors'].__setitem__('binding',None))
reject('source authorization',lambda p,m:p.__setitem__('execution_authorization',True))
reject('extra top-level parameter',lambda p,m:p.__setitem__('unreviewed',True))
reject('wrong root path',lambda p,m:p['paths'].__setitem__('capsule',str(C/'unapproved.json')))
reject('actual declaration hash mismatch',lambda p,m:p['descriptors']['binding'].__setitem__('sha256','f'*64))
reject('ordinary preparation schema',lambda p,m:alter_record(p,m,'preparation_result',lambda d:d.__setitem__('schema','persistent_string_promotion_v8_boundary_preparation_v1')))
reject('map field recursion',lambda p,m:p['extra_review_maps'][0].__setitem__('field','all_nested_descriptors'))
reject('boolean map count',lambda p,m:p['extra_review_maps'][0].__setitem__('declared_count',True))
reject('wrong map count',lambda p,m:p['extra_review_maps'][0].__setitem__('declared_count',2))
reject('wrong source pass field',lambda p,m:p['extra_review_maps'][0].__setitem__('required_pass_field','actual_acceptance'))
reject('duplicate direct authority',lambda p,m:p['extra_control_refs'].append(copy.deepcopy(p['extra_control_refs'][0])))
reject('duplicate named map',lambda p,m:p['extra_review_maps'].append(copy.deepcopy(p['extra_review_maps'][0])))
reject('unreserved U count',lambda p,m:p.__setitem__('expected_u_files',16383))
reject('boolean U count',lambda p,m:p.__setitem__('expected_u_files',True))
reject('U count omits original',lambda p,m:p.__setitem__('expected_u_files',1))
reject('U cap equality strict',lambda p,m:p.__setitem__('expected_u_bytes',2*2**30))
reject('boolean byte census',lambda p,m:p.__setitem__('expected_u_bytes',True))
def extra_map_change(p,m,change):
 ref=p['extra_review_maps'][0]['descriptor'];d=json.loads(m[ref['path']]);change(d);b=enc(d);m[ref['path']]=b;ref['sha256']=sha(b)
reject('failed extra review',lambda p,m:extra_map_change(p,m,lambda d:d.__setitem__('source_review_passed',False)))
reject('extra review runtime authority',lambda p,m:extra_map_change(p,m,lambda d:d.__setitem__('execution_authorization',True)))
reject('extra review proof authority',lambda p,m:extra_map_change(p,m,lambda d:d.__setitem__('proof_acceptance',True)))
reject('map conflicts original pin',lambda p,m:extra_map_change(p,m,lambda d:d.__setitem__('checked_files',{leaf:'f'*64})))
for name in ('capsule','boundary_output','writer_output','writer_request','boundary_acceptance','gate','root_launch_directory'):
 reject('future exact '+name,lambda p,m,name=name:extra_map_change(p,m,lambda d:d.__setitem__('checked_files',{paths[name]:'f'*64})))
 reject('future child '+name,lambda p,m,name=name:extra_map_change(p,m,lambda d:d.__setitem__('checked_files',{paths[name]+'/child':'f'*64})))
def bad_review_json(p,m,b):
 ref=p['extra_review_maps'][0]['descriptor'];m[ref['path']]=b;ref['sha256']=sha(b)
reject('duplicate JSON fields',lambda p,m:bad_review_json(p,m,b'{"proof_acceptance":false,"proof_acceptance":true}'))
reject('overflow JSON number',lambda p,m:bad_review_json(p,m,b'{"number":1e999}'))
reject('nonfinite JSON constant',lambda p,m:bad_review_json(p,m,b'{"number":NaN}'))
# Execute only the four new helper definitions against a fictional callback and
# dictionaries. No original operational consumer top-level or filesystem reader.
tree=ast.parse(fragment);functions=[n for n in tree.body if isinstance(n,ast.FunctionDef)]
calls=[];runtime_pins=copy.deepcopy(prepared['complete_input_refs'])
def add(path,digest):
 assert path not in runtime_pins or runtime_pins[path]==digest
 runtime_pins[path]=digest
def read(path,digest):
 calls.append(path);b=metadata[path];assert sha(b)==digest;add(path,digest);return b
runtime={'Path':PurePosixPath,'R':R,'C':C,'json':json,'pins':runtime_pins,'read':read,'add':add,'binding':copy.deepcopy(binding),'prepared':copy.deepcopy(prepared),'EXPLICIT_CONTROL_REFS':parameters['extra_control_refs'],'EXPLICIT_REVIEW_MAPS':parameters['extra_review_maps'],'EXPLICIT_FORBIDDEN':ns['forbidden_paths'](paths)}
exec(compile(ast.Module(body=functions,type_ignores=[]),'<fictional new closure helpers>','exec'),runtime)
runtime['include_explicit_controls']();runtime['validate_expanded_closure']()
ck(calls==[direct['path'],map_ref['path']],'only explicit supplying metadata read exactly once')
ck(runtime_pins=={**prepared['complete_input_refs'],direct['path']:direct['sha256'],map_ref['path']:map_ref['sha256'],extra_leaf:map_doc['checked_files'][extra_leaf]},'exact original plus explicit supplying records and one shallow map')
for bad in [b'{"x":1,"x":2}',b'{"x":1e999}',b'{"x":NaN}']:
 try:runtime['explicit_review_json'](bad)
 except(ValueError,AssertionError):checks.append('runtime strict JSON rejection')
 else:raise AssertionError('runtime strict JSON')
# Bad retained hash cannot become an added map leaf.
saved=metadata[map_ref['path']];metadata[map_ref['path']]=b'changed'
try:runtime['include_explicit_controls']()
except AssertionError:checks.append('same runtime descriptor hash required')
else:raise AssertionError('changed metadata accepted')
metadata[map_ref['path']]=saved
for name in ('capsule','boundary_output','writer_output','writer_request','boundary_acceptance','gate','root_launch_directory'):
 runtime_pins[paths[name]]='f'*64
 try:runtime['validate_expanded_closure']()
 except AssertionError:checks.append('runtime final closure rejects '+name)
 else:raise AssertionError('runtime cycle accepted')
 del runtime_pins[paths[name]]
old=runtime['prepared']['complete_input_refs'];runtime['prepared']['complete_input_refs']={leaf:zero}
try:runtime['validate_expanded_closure']()
except AssertionError:checks.append('original history obligation cannot be pruned')
else:raise AssertionError('history omitted')
runtime['prepared']['complete_input_refs']=old
report={'schema':'promotion_v13_boundary_control_fictional_source_checks_v1','checks':checks,'check_count':len(checks),'checked_source_files':reads,'conservation':reports,'fictional_actual_records_and_paths':True,'fictional_parameters_saved':False,'generated_operational_source_candidates_saved':False,'only_new_helpers_called_with_in_memory_callbacks':True,'original_consumer_top_level_called':False,'payload_or_provider_operations_performed':False,'runtime_controls_created':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(H/'source-checks-v5.json').open('xb')as f:f.write(enc(report))
print(json.dumps({'check_count':len(checks),'source_check_sha256':sha(enc(report)),'issuer_literal_occurrences':reports['issuer']['literal_occurrences'],'confirmer_literal_occurrences':reports['confirmer']['literal_occurrences'],'runtime_controls_created':False,'full_port_complete':False},sort_keys=True))
