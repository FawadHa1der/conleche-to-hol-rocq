"""Pure staged writer and boundary source packets; no placement or runtime calls."""
import ast,copy,hashlib,json
from pathlib import PurePosixPath
R='/workspace/conleche-to-hol-rocq';C=R+'/verification/cloud';E=C+'/evidence';D=E+'/persistent-string-promotion-boundary-selection-v10-draft'
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
FIXED={
 'capture_packet':{'path':D+'/capture-packet-source-v1/build.py','sha256':'39fba8d1d8358ec4d28ea47c0f87941eb549a281ca401d2d36d3683b7ebcc6c9'},
 'capture_packet_root':{'path':C+'/persistent-string-promotion-v13-capture-packet-root-source-review-v1.json','sha256':'1537ec1adf2313ee2dab5e2d00a5ef6ee92c5eea3bf25ac9d724a6cd6b7c9c97'},
 'capture_packet_peer':{'path':D+'/capture-packet-independent-v1/review.json','sha256':'bd99777411fe389c0d6d696591572bebb5cc6ed542f1fb8e4e9bb732cef7a2ef'},
 'collector':{'path':E+'/persistent-string-promotion-final-absence-source-v7/collector.py','sha256':'4a0eac1e2c6fd5dac4d99bbe8aa7527a715613040bc60fc6a21f3d93485520c6'},
 'scan_template':{'path':E+'/persistent-string-promotion-final-absence-source-v7/command-template.json','sha256':'324886debceb676342ddb2c16753fce26d24e63ad2b8b4222c20f13088d68739'},
 'collector_root':{'path':C+'/persistent-string-promotion-final-absence-root-source-review-v7.json','sha256':'884ee5e3fa2e814905e6a311bf7737c69e52049b74da6772ab8ce02cfaa1fd68'},
 'guard_template':{'path':E+'/persistent-string-promotion-recovery-gate-source-v13/guard-command-template.json','sha256':'21de5d2c2ec5d6204072cdc5fc67907f27ad7f4fca5f44b309d1e08297e69b11'},
 'combined_root':{'path':C+'/persistent-string-promotion-recovery-root-source-review-v13.json','sha256':'19a88b4ded215981b4eee45bab3c9187152f3fd0599ea607ccb02b261fd0552c'},
 'old_context':{'path':E+'/persistent-string-promotion-final-boundary-review-source-v6/concrete-source-context.json','sha256':'c6e8fcbb82cc43975a90bebf398dd56cd3f479b8bdcb3b2bef56f3b312364d84'},
 'old_contract':{'path':E+'/persistent-string-promotion-final-boundary-review-source-v6/CONTRACT.json','sha256':'8aac2cf685eeae62ca51d43ca35e826f1e92aa6cc717d442aa9baa9cd0411cfa'},
 'old_writer_closure':{'path':E+'/persistent-string-promotion-final-boundary-review-source-v6/writer-closure-requirements.json','sha256':'6e6fb8d38c664c4c545a8c40d1a4507a6f79dce66d3195435fee5ba260781269'},
 'old_implementation':{'path':E+'/persistent-string-promotion-final-boundary-review-source-v6/required-implementation-pins.json','sha256':'4659a6c48274dc156b88167daf6af4d1e40b86a048c245205f338fff92667410'},
}
BASELINES={
 'writer':{'path':E+'/persistent-string-promotion-gate-materialization-source-v5/materialize.py','sha256':'de5a060168f8a68851948289f20daa191035bfb0f0da35daae5a2301f67eae77'},
 'writer_command':{'path':E+'/persistent-string-promotion-gate-materialization-source-v5/command-template.json','sha256':'a47def7a08b10eb47190ac637f60916e5ebc1d3d1deda1d2136346eee5ce29ec'},
 'writer_request':{'path':E+'/persistent-string-promotion-gate-materialization-source-v5/root-request-template.json','sha256':'11e87f5465cb16ad6617019a26434d5f0c74674bce20b9418bd8f76b4fdede45'},
 'writer_terminal':{'path':E+'/persistent-string-promotion-gate-materialization-source-v5/terminal-collection-contract.json','sha256':'4648c1f9c1b1f48465da1590bad6f22c58f7921efdc6720e09e2ca7526e63cfa'},
 'writer_guard':{'path':E+'/persistent-string-promotion-gate-materialization-source-v5/guard-command-template.json','sha256':'c2f3f443a146087d39b34ee2dcc17a02c48c9fc30921effd36815870c885ed42'},
 'boundary':{'path':E+'/persistent-string-promotion-final-boundary-review-source-v6/review.py','sha256':'23384f1a1c7d68d1c478902d432be0b4e0c73d9b8d530f3542fa262dfdb10f68'},
 'boundary_command':{'path':E+'/persistent-string-promotion-final-boundary-review-source-v6/command-template.json','sha256':'f37be26c1d2402619bf1833cba26ccbfcd380203ca2d4009c055ec3c358b983b'},
 'boundary_capsule':{'path':E+'/persistent-string-promotion-final-boundary-review-source-v6/capsule-template.json','sha256':'5d0da32e9ef2c297ef50199c52875ae12238c141370550bd8c3e5681d3d6960e'},
 'boundary_terminal':{'path':E+'/persistent-string-promotion-final-boundary-review-source-v6/terminal-collection-contract.json','sha256':'da2dc3478eee9c217bc03935b623a7c7512bb4204a9fe1cf960e88dd859fed3f'},
}
BASE_KEYS={'schema','source_observation','binding','selected_history','binding_builder_root_review',*FALSE}
BOUNDARY_KEYS=BASE_KEYS|{'capture_generation','capture_root_review','writer_root_review','boundary_reviewer'}
def need(value,message):
 if not value:raise ValueError(message)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def encoded(value):
 raw=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();need(len(raw)<=16*2**20,'bounded generated source metadata');return raw
def ref(path,raw):return {'path':path,'sha256':digest(raw)}
def module(raw,path):
 scope={'__name__':'_held_boundary_writer_component','__file__':path};exec(compile(raw,path,'exec',dont_inherit=True,optimize=0),scope);return scope
def named(tree,name):
 values=[n.value for n in tree.body if isinstance(n,ast.Assign)and any(isinstance(t,ast.Name)and t.id==name for t in n.targets)]
 need(len(values)==1,'one exact assignment '+name);return values[0]
def source_tables(raw):
 tree=ast.parse(raw);src=ast.literal_eval(ast.unparse(named(tree,'SOURCES')).replace('Path(', '('))
 req=ast.literal_eval(named(tree,'REQUIRED_CONTROL_PINS'))
 return {k:{'path':v[0],'sha256':v[1]}for k,v in src.items()},req
def merge(dst,source,label,descriptor):
 need(type(source)is dict,'explicit finite map '+label)
 for p,h in source.items():
  descriptor({'path':p,'sha256':h});need(p not in dst or dst[p]==h,'exact control conflict '+p);dst[p]=h
 need(len(dst)<=16384,'bounded explicit control map')
def source_root(m,value,required,helper,label):
 record=m.doc(value)
 need(record['issuer']=='root'and record['source_review_passed']is True and record['blocking_findings']==[],'current passed root source '+label)
 need(all(record[k]is False for k in FALSE),'source-only root scope '+label)
 need(type(record['checked_files'])is dict and all(record['checked_files'].get(p)==h for p,h in required.items()),'complete exact source controls '+label)
 for p,h in record['checked_files'].items():helper['descriptor']({'path':p,'sha256':h})
 return record
def common(parameters,raws,role):
 keys=BASE_KEYS if role=='writer'else BOUNDARY_KEYS
 need(type(parameters)is dict and set(parameters)==keys,'closed '+role+' source parameters')
 need(parameters['schema']=='promotion_v13_held_'+role+'_packet_parameters_v1'and all(parameters[k]is False for k in FALSE),'held source authority')
 raw=raws.get(FIXED['capture_packet']['path']);need(type(raw)is bytes and digest(raw)==FIXED['capture_packet']['sha256'],'exact reviewed capture helper component')
 helper=module(raw,FIXED['capture_packet']['path'])
 br=helper['FIXED']['binder'];binder_raw=raws.get(br['path']);need(type(binder_raw)is bytes and digest(binder_raw)==br['sha256'],'exact binder02 validator')
 binder=module(binder_raw,br['path']);m=binder['AuthenticatedMetadata'](raws)
 for key in ('source_observation','binding','selected_history','binding_builder_root_review'):helper['descriptor'](parameters[key])
 need(parameters['binding']['path']==D+'/boundary-bindings.draft.json'and parameters['selected_history']['path']==D+'/history-selection.json','fixed original selection paths')
 m.raw(br);m.raw(FIXED['capture_packet'])
 helper['clearance'](m,FIXED['capture_packet_root'],FIXED['capture_packet_peer'],FIXED['capture_packet'])
 root=helper['clearance'](m,parameters['binding_builder_root_review'],helper['FIXED']['binder_peer'],br)
 binding,history,pins,total,stamp=helper['validate_binding'](m,parameters,binder)
 need(binder['utc'](root['recorded_utc'])<=stamp,'binding follows selected source clearance')
 helper['clearance'](m,helper['FIXED']['downstream_root'],helper['FIXED']['downstream_peer'],helper['FIXED']['downstream'])
 downstream=helper['loader'](m,helper['FIXED']['downstream'])
 p=m.doc(helper['FIXED']['known_parameters']);paths=m.doc(helper['FIXED']['path_proposal'])['paths']
 p['dependencies']['physical_selection']=parameters['binding'];p['paths']=copy.deepcopy(paths);p['physical_selection_count']=len(pins);p['physical_selection_bytes']=total
 for value in p['dependencies'].values():m.raw(value)
 components={name:m.raw(helper['FIXED'][name])for name in downstream['COMPONENT_SHA']}
 context=m.doc(FIXED['old_context']);contract=m.doc(FIXED['old_contract']);writer_closure=m.doc(FIXED['old_writer_closure']);implementation=m.doc(FIXED['old_implementation'])
 ancestry=context['required_root_driver_clearance_context_pins']
 need(type(ancestry)is dict and len(ancestry)==251 and all(pins.get(q)==h for q,h in ancestry.items()),'all251 ancestral controls retained in original physical map')
 need(len(contract['source_clearances'])==7 and len(writer_closure['fixed_source_control_pins'])==6,'full baseline named source/control obligations')
 return m,helper,binder,downstream,p,paths,components,context,contract,writer_closure,implementation

def command_template(old,source,role,paths):
 value=copy.deepcopy(old)
 need(len(value['argv'])==9 and value['argv'][5:8]==[BASELINES[role]['path'],BASELINES[role]['sha256'],BASELINES[role]['sha256']]and value['argv'][8]is None,'exact inert '+role+' command shape')
 value['argv'][5:8]=[source['path'],source['sha256'],source['sha256']]
 key='root_request_path'if role=='writer'else'capsule_path';value[key]=paths['REQUEST']if role=='writer'else paths['CAPSULE']
 need(value['argv'][:5]==old['argv'][:5]and value['argv'][8]is None,'unchanged complete interpreter/loader and late hash NULL')
 need(set(value)==set(old)and all(value[k]==old[k]for k in old.keys()-{'argv',key}),'unchanged other command fields')
 return value
def terminal_template(old,role,paths):
 value=copy.deepcopy(old)
 value['collection_path']=E+'/persistent-string-promotion-'+('gate-materialization'if role=='writer'else'final-boundary-review')+'-root-launch-v9/tool-terminal-collection.json'
 value['outcome_path']=(paths['ATTEMPT']if role=='writer'else paths['OUT'])+'/outcome.json'
 need(len(value['collection_fields'])==11 and value['poll_fields']==['tool','arguments','tool_result','recorded_utc'],'unchanged full11 terminal shape')
 need(set(value)==set(old)and all(value[k]==old[k]for k in old.keys()-{'collection_path','outcome_path'}),'only terminal generation paths changed')
 return value

def build_writer(parameters,authenticated_metadata):
 m,h,b,d,p,paths,components,context,contract,closure,implementation=common(parameters,authenticated_metadata,'writer')
 source,conservation=d['build_role']('writer',m.raw(BASELINES['writer']),components,p);sr=ref(paths['writer']['SELF'],source);directory=str(PurePosixPath(sr['path']).parent)
 command=command_template(m.doc(BASELINES['writer_command']),sr,'writer',paths['writer'])
 old_request=m.doc(BASELINES['writer_request']);request=copy.deepcopy(old_request);request['source']=sr
 need(len(request)==15 and all(h['same'](request[k],old_request[k])for k in request.keys()-{'source'}),'exact15 inert writer fields; only source changes')
 need(all(request[k]is None for k in ('issued_utc','root_source_review','capsule','independent_boundary_review','preparation_root_acceptance','boundary_root_acceptance')),'late writer request controls stay NULL')
 terminal=terminal_template(m.doc(BASELINES['writer_terminal']),'writer',paths['writer'])
 guard_raw=m.raw(FIXED['guard_template']);guard=h['strict'](guard_raw);old_guard=m.doc(BASELINES['writer_guard']);combined=m.doc(FIXED['combined_root'])
 need(combined['issuer']=='root'and combined['source_review_passed']is True and combined['blocking_findings']==[],'fixed combined guard source clearance')
 for value in (FIXED['guard_template'],guard['guard'],guard['outer']):
  need(combined['checked_files'].get(value['path'])==value['sha256'],'guard dispatch exact root pin');m.raw(value)
 need(set(guard)==set(old_guard)and all(h['same'](guard[k],old_guard[k])for k in guard.keys()-{'schema','argv','guard','outer'}),'reviewed V13 guard template conservative retarget')
 need(guard['argv'][:5]==old_guard['argv'][:5]and guard['argv'][5:]==[guard['guard']['path'],guard['guard']['sha256'],paths['boundary']['GATE'],None],'unchanged guard loader and final gate SHA NULL')
 need(guard['actual_gate']is guard['actual_command_request']is None and all(guard[k]is False for k in FALSE),'guard template inert')
 files={sr['path']:source,directory+'/command-template.json':encoded(command),directory+'/root-request-template.json':encoded(request),directory+'/terminal-collection-contract.json':encoded(terminal),directory+'/guard-command-template.json':guard_raw}
 return files,{'schema':'promotion_v13_held_writer_packet_conservation_v1','parameters':copy.deepcopy(parameters),'source':sr,'files':{q:ref(q,raw)for q,raw in sorted(files.items())},'source_conservation':conservation,'source_parameters':p,'ancestral_context':FIXED['old_context'],'all251_ancestral_controls_preserved':True,'baseline_writer_control_obligations':closure['fixed_source_control_pins'],'guard_template_exact_reviewed_bytes':FIXED['guard_template'],'request_only_source_changed':True,'interpreter_loader_and_full11_unchanged':True,'checked_metadata_files':dict(sorted(m.checked.items())),'concrete_sources_placed':False,'actual_runtime_main_called':False,'final_context_authority_issued':False,**FALSE}

def capture_controls(m,parameters,h,paths,runtime_dependencies):
 generation=m.doc(parameters['capture_generation'])
 need(generation['schema']=='promotion_v13_root_capture_packet_source_generation_v1'and generation['issuer']=='root'and generation['source']==FIXED['capture_packet'],'selected capture source generation')
 need(generation['root_source_review']==FIXED['capture_packet_root']and generation['independent_source_review']==FIXED['capture_packet_peer'],'capture generation reviewed wrapper joins')
 need(generation['six_source_and_inert_template_files_written']is True and generation['late_root_review_hash_and_issuance_still_null']is True,'complete inert capture generation')
 need(all(generation[k]is False for k in ('runtime_admission','operational_request_or_acceptance_issued','preparation_or_provider_or_runtime_main_called',*FALSE)),'capture source generation is not runtime acceptance')
 sized=generation['parameters'];need(type(sized)is dict and set(sized)=={'path','sha256','bytes'},'sized source parameters descriptor')
 pr={k:sized[k]for k in ('path','sha256')};raw=m.raw(pr);need(type(sized['bytes'])is int and len(raw)==sized['bytes'],'exact capture parameter bytes')
 cp=h['strict'](raw)
 for key in ('source_observation','binding','selected_history','binding_builder_root_review'):need(cp[key]==parameters[key],'capture generation shares exact '+key)
 expected={h['CAPTURE']+'/'+name for name in ('prepare.py','command-template.json','root-request-template.json','terminal-collection-contract.json','acceptance/confirm-preparation.candidate.py')}|{h['ACCEPTANCE_CONTRACT']}
 need(type(generation['outputs'])is dict and set(generation['outputs'])==expected,'six exact source output paths')
 refs={}
 for path,row in generation['outputs'].items():
  need(type(row)is dict and set(row)=={'path','sha256','bytes'}and row['path']==path and type(row['bytes'])is int,'exact sized source output descriptor')
  value={k:row[k]for k in ('path','sha256')};raw=m.raw(value);need(len(raw)==row['bytes'],'exact generated source length');refs[path]=value
 root=source_root(m,parameters['capture_root_review'],{**{q:r['sha256']for q,r in refs.items()},**runtime_dependencies},h,'capture')
 need(parameters['capture_root_review']['path']==paths['capture']['RUNNER_REVIEW'],'current exact capture root review path')
 request=h['strict'](m.raw(refs[h['CAPTURE']+'/root-request-template.json']))
 need(request['binding']==parameters['binding']and request['runner_root_source_review']=={'path':paths['capture']['RUNNER_REVIEW'],'sha256':None}and request['issued_utc']is None,'capture late review/issuance placeholders remain inert')
 return refs,root,generation

def build_boundary(parameters,authenticated_metadata):
 m,h,b,d,p,paths,components,context,contract,closure,implementation=common(parameters,authenticated_metadata,'boundary')
 for key in ('capture_generation','capture_root_review','writer_root_review'):h['descriptor'](parameters[key])
 need(type(parameters['boundary_reviewer'])is str and 0<len(parameters['boundary_reviewer'])<=100,'explicit boundary reviewer')
 runtime_dependencies={v['path']:v['sha256']for v in (p['dependencies']['materializer'],p['dependencies']['materializer_root_review'],d['SUMMARY_SOURCE'],d['POLICY'])}
 refs,capture_root,generation=capture_controls(m,parameters,h,paths,runtime_dependencies)
 writer_parameters={key:value for key,value in parameters.items()if key in BASE_KEYS};writer_parameters['schema']='promotion_v13_held_writer_packet_parameters_v1'
 writer_files,writer_report=build_writer(writer_parameters,authenticated_metadata)
 writer_root=source_root(m,parameters['writer_root_review'],{**{q:digest(raw)for q,raw in writer_files.items()},**runtime_dependencies},h,'writer')
 need(parameters['writer_root_review']['path']==paths['writer']['ROOT_REVIEW'],'current exact writer root review path')
 collector=source_root(m,FIXED['collector_root'],{FIXED['collector']['path']:FIXED['collector']['sha256'],FIXED['scan_template']['path']:FIXED['scan_template']['sha256']},h,'collector')
 for value in (FIXED['collector'],FIXED['scan_template']):m.raw(value)
 p['boundary_sources']={'builder':p['dependencies']['materializer'],'collector':FIXED['collector'],'scan_template':FIXED['scan_template'],'preparation':refs[h['CAPTURE']+'/prepare.py'],'preparation_template':refs[h['CAPTURE']+'/command-template.json'],'preparation_contract':refs[h['CAPTURE']+'/terminal-collection-contract.json'],'preparation_acceptance_contract':refs[h['ACCEPTANCE_CONTRACT']]}
 p['boundary_reviewer']=parameters['boundary_reviewer']
 controls={};ancestry=context['required_root_driver_clearance_context_pins']
 for label,items in [('ancestry251',ancestry),('capture_root.checked_files',capture_root['checked_files']),('writer_root.checked_files',writer_root['checked_files']),('collector_root.checked_files',collector['checked_files'])]:merge(controls,items,label,h['descriptor'])
 explicit=[*p['dependencies'].values(),*p['boundary_sources'].values(),d['SUMMARY_SOURCE'],d['POLICY'],FIXED['collector_root'],parameters['capture_root_review'],parameters['writer_root_review'],parameters['capture_generation'],parameters['source_observation'],parameters['selected_history'],parameters['binding_builder_root_review']]
 merge(controls,{v['path']:v['sha256']for v in explicit},'explicit current source controls',h['descriptor'])
 # The new boundary source and its future review/output cannot select themselves.
 forbidden_files={paths['boundary']['SELF'],paths['boundary']['ROOT_REVIEW'],paths['boundary']['CAPSULE'],paths['boundary']['REPORT'],paths['boundary']['GATE'],paths['writer']['REQUEST'],paths['writer']['BOUNDARY_ACCEPTANCE']}
 forbidden_dirs={paths['boundary']['HERE'],paths['boundary']['OUT'],paths['writer']['ATTEMPT'],str(PurePosixPath(paths['writer']['BOUNDARY_COLLECTION']).parent)}
 need(all(q not in forbidden_files and q not in forbidden_dirs and not any(q.startswith(z+'/')for z in forbidden_dirs)for q in controls),'no future boundary/writer output or self-hash cycle in static controls')
 p['boundary_additional_controls']=dict(sorted(controls.items()))
 baseline=m.raw(BASELINES['boundary']);old_sources,old_required=source_tables(baseline)
 need(len(old_sources)==11 and len(old_required)==4,'all baseline source/control roles present')
 source,conservation=d['build_role']('boundary',baseline,components,p);sr=ref(paths['boundary']['SELF'],source);directory=paths['boundary']['HERE']
 sources,required=source_tables(source)
 need(set(sources)==set(old_sources)|{'summary_contract','summary_policy'},'13 source roles with only two summary additions')
 for name in set(old_sources)-set(p['boundary_sources']):need(sources[name]==old_sources[name],'unretargeted source role preserved '+name)
 need(all(required.get(q)==v for q,v in {**old_required,**controls}.items()),'all ancestral and current runtime controls preserved')
 bootstrap=implementation['bootstrap_sources']
 for value in sources.values():m.raw(value)
 for q,sha in bootstrap.items():m.raw({'path':q,'sha256':sha})
 implementation_map={sr['path']:sr['sha256'],**{v['path']:v['sha256']for v in sources.values()},**bootstrap}
 need(len(implementation_map)==17,'exact SELF+13SOURCES+3BOOTSTRAP implementation union')
 command=command_template(m.doc(BASELINES['boundary_command']),sr,'boundary',paths['boundary'])
 old_capsule=m.doc(BASELINES['boundary_capsule']);capsule=copy.deepcopy(old_capsule)
 null_paths={'root_source_review':paths['boundary']['ROOT_REVIEW'],'original_preparation':paths['capture']['DEST']+'/preparation-result.json','preparation_collection':h['ROOT_LAUNCH']+'/tool-terminal-collection.json','preparation_outcome':paths['capture']['ATTEMPT']+'/outcome.json','scan_activation':C+'/persistent-string-promotion-final-absence-root-disposition-v8.json','scan_collection':E+'/persistent-string-promotion-final-absence-root-launch-v8/tool-terminal-collection.json','scan_outcome':E+'/persistent-string-promotion-final-absence-v8/outcome.json','scan_raw':E+'/persistent-string-promotion-final-absence-v8/raw-scan.json','final_absence':E+'/persistent-string-promotion-final-absence-v8/root-one-shot-absence.json'}
 capsule.update(source=sr,original_binding=parameters['binding'],**{k:{'path':path,'sha256':None}for k,path in null_paths.items()})
 descriptors={k:v for k,v in capsule.items()if type(v)is dict and set(v)=={'path','sha256'}}
 need(len(capsule)==20 and len(descriptors)==11 and sum(v['sha256']is None for v in descriptors.values())==9,'exact capsule two-fixed plus nine-NULL pattern')
 need(all(h['same'](capsule[k],old_capsule[k])for k in capsule.keys()-set(descriptors))and capsule['recorded_utc']is None and capsule['input_refs']=={},'all non-descriptor inert capsule fields unchanged')
 terminal=terminal_template(m.doc(BASELINES['boundary_terminal']),'boundary',paths['boundary'])
 files={sr['path']:source,directory+'/command-template.json':encoded(command),directory+'/capsule-template.json':encoded(capsule),directory+'/terminal-collection-contract.json':encoded(terminal)}
 mappings={'builder_root':p['dependencies']['materializer_root_review'],'collector_root':FIXED['collector_root'],'preparation_root':parameters['capture_root_review'],'selection_root':parameters['source_observation'],'writer_root':parameters['writer_root_review'],'post_root':None,'prior_boundary_refusal':contract['source_clearances']['prior_boundary_refusal']}
 need(set(mappings)==set(contract['source_clearances']),'all seven baseline source-clearance roles traced')
 return files,{'schema':'promotion_v13_held_boundary_packet_conservation_v1','parameters':copy.deepcopy(parameters),'source':sr,'files':{q:ref(q,raw)for q,raw in sorted(files.items())},'source_conservation':conservation,'source_parameters':p,'old_source_clearance_roles':contract['source_clearances'],'current_source_clearance_roles':mappings,'all251_ancestral_controls_preserved':True,'ancestral_context':FIXED['old_context'],'preserved_ancestral_context_pins':ancestry,'complete_current_static_control_pins':dict(sorted(required.items())),'required_runtime_implementation_pins':dict(sorted(implementation_map.items())),'runtime_implementation_count':17,'inherited_bootstrap_pins':bootstrap,'current_writer_fixed_source_controls':{q:digest(raw)for q,raw in sorted(writer_files.items())},'current_writer_root_checked_map':writer_root['checked_files'],'later_context_finalization_required':{'writer_post_root_source_review':None,'writer_issuer_root_source_review':None},'later_context_finalization_is_mandatory_before_authority_issuance':True,'capsule_exact_two_fixed_nine_null':True,'full11_terminal_and_all_resource_caps_preserved':True,'checked_metadata_files':dict(sorted(m.checked.items())),'context_payload_maps_recursively_followed':False,'final_context_authority_issued':False,'concrete_sources_placed':False,'actual_runtime_main_called':False,**FALSE}
