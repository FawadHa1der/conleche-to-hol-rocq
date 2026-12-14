"""Pure held capture-packet composition. Never place files or invoke runtime main."""
import copy,hashlib,json,math,re
from pathlib import PurePosixPath
R='/workspace/conleche-to-hol-rocq';C=R+'/verification/cloud';E=C+'/evidence';D='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft'
CAPTURE='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-source-v10'
ROOT_LAUNCH='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-root-launch-v11'
ACCEPTANCE_CONTRACT='/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json'
ACCEPTANCE=C+'/persistent-string-promotion-boundary-preparation-root-actual-acceptance-v8.json'
FALSE={'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
FIXED={'binder': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/binding-source-v1/build.draft03.py', 'sha256': '696e84ba4202865adad464440e4106569b1c73800689235f6660ba5b0908ba5b'}, 'binder_peer': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-boundary-selection-v11-draft/binding-independent-v1/review.json', 'sha256': 'de27acfccefa0d09632eed9bd50c50274ad87b4c19a3b2387b58bc02fdd3af4e'}, 'downstream': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-downstream-summary-integration-source-v1/build.py', 'sha256': '3a25e4cc1e7e5e7d0b2bccbd93294dcf1ad28482dc5608a3bb44ccb4d942289f'}, 'downstream_root': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-v13-downstream-summary-root-source-review-v1.json', 'sha256': 'dd69f95b56be15e392b32f1a22ffb97e26a3a5ffb9b7b7479ae94e1aacd18676'}, 'downstream_peer': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-downstream-summary-integration-independent-v1/review.json', 'sha256': '2ac3227ea320880fffe5f01fc7d7eef62bd3606f3fccb9f5bfcc8db2bb53897e'}, 'known_parameters': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-downstream-summary-integration-source-v1/PARAMETERS.known.json', 'sha256': '6340fae368ddf7a122e78c48a58f300da76ee1d8a4bec58831f3a4511067ed29'}, 'path_proposal': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-root-path-proposal-v2/paths.json', 'sha256': '55b15c2509667ad54756b9e52658a78af765204175220d85989c4dcbb7e06028'}, 'compact_builder': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-targeted-compact-metadata-source-v1/build.py', 'sha256': '31b8e8ab6e5ac4ecf6a88bb9f3c25fdbd43395d33cb566b7151ca97b8a0e387d'}, 'compact_fragment': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-targeted-compact-metadata-source-v1/compact_metadata.py', 'sha256': 'fbe5fc8b5773b8f89df1565cdc5199b3713ad966f3879eb7805bbda7e77d1962'}, 'retained_summary': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-downstream-summary-integration-source-v1/retained_summary.py', 'sha256': '4784802536acbf98ab0a3fce054a835c1252b68306ef322733dbf4a7ca08dc69'}, 'integration_fragments': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-downstream-summary-integration-source-v1/integration_fragments.py', 'sha256': '98e7307e50b11235c4c1f60459f13c85f519dc715ff362f4a6eecaec1b8dd51e'}, 'core2': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-post-acceptance-source-v1/build.py', 'sha256': '2399b15ddcddd9afe74caa395455e385e4dab62f2d9d9b6612b39218eb86ebd1'}, 'core2_fragment': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-post-acceptance-source-v1/metadata_summary.py', 'sha256': '784a426b80e929e9554fbf0cc4827f6732cc8326332ad5e47675132a45fa6b9d'}, 'core2_root': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/persistent-string-promotion-v13-post-acceptance-root-source-review-v1.json', 'sha256': '4c126a030566baa886566853ce6fc37e9c4f909102e4bd04f4c8abf2934d03e8'}, 'core2_peer': {'path': '/workspace/conleche-to-hol-rocq/verification/cloud/evidence/persistent-string-promotion-v13-post-acceptance-integration-independent-v1/final-review.json', 'sha256': '21d70b7cbc017b20599c23113df56aacdef6ca01e3de58bc35079f643f169665'}}
BASELINES={
 'capture':{'path':E+'/persistent-string-promotion-boundary-preparation-source-v8/prepare.py','sha256':'ffc406b39946977a52a1b3e370bee871b35c5074d588979a54d1e683b3a73f15'},
 'command':{'path':E+'/persistent-string-promotion-boundary-preparation-source-v8/command-template.json','sha256':'4281a7c422848549fade921553e5e5a7cf2e90aea0766701f4ea73c1703d9ff2'},
 'request':{'path':E+'/persistent-string-promotion-boundary-preparation-source-v8/root-request-template.json','sha256':'22582f8a5761517bae31e62081c6a31361ad881e68f15530b372d066ef3a608c'},
 'terminal':{'path':E+'/persistent-string-promotion-boundary-preparation-source-v8/terminal-collection-contract.json','sha256':'bdf3b0b4c31528b81caee24ddb940a3018f6fdd4f0779351bd82571122a45bf0'},
 'acceptance':{'path':E+'/persistent-string-promotion-boundary-preparation-acceptance-contract-v9.json','sha256':'c1ee8589d378819348a9ef8636e57e041a3674981dcb237ee54c0b80541fb231'},
 'confirmer':{'path':E+'/persistent-string-promotion-boundary-preparation-source-v8/acceptance/confirm-preparation.candidate.py','sha256':'893755baaf13201d03f4cf7f902e4bb3447304683a4ebe7625507cd2ba08a494'},
}
def need(value,message):
 if not value:raise ValueError(message)
def digest(raw):return hashlib.sha256(raw).hexdigest()
def same(a,b):
 if type(a)is not type(b):return False
 if type(a)is dict:return a.keys()==b.keys()and all(same(a[k],b[k])for k in a)
 if type(a)is list:return len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))
 return a==b
def descriptor(value):
 need(type(value)is dict and set(value)=={'path','sha256'},'exact descriptor')
 p,h=value['path'],value['sha256'];need(type(p)is str and p.startswith('/')and len(p)<=4096 and chr(0)not in p and chr(92)not in p and str(PurePosixPath(p))==p and '..'not in PurePosixPath(p).parts,'canonical descriptor path')
 need(type(h)is str and re.fullmatch('[0-9a-f]{64}',h)is not None,'exact SHA256');return p,h
def pairs(items):
 out={}
 for k,v in items:need(type(k)is str and k not in out,'unique JSON keys');out[k]=v
 return out
def floating(text):
 value=float(text);need(math.isfinite(value),'finite JSON number');return value
def strict(raw):return json.loads(raw,object_pairs_hook=pairs,parse_float=floating,parse_constant=lambda x:(_ for _ in ()).throw(ValueError('finite JSON')))
def encode(value):
 raw=(json.dumps(value,indent=2,sort_keys=True,allow_nan=False)+'\n').encode();need(len(raw)<=16*2**20,'bounded generated control metadata');return raw
def ref(path,raw):return {'path':path,'sha256':digest(raw)}
def loader(m,value):
 raw=m.raw(value);scope={'__name__':'_held_capture_source_component','__file__':value['path']}
 exec(compile(raw,value['path'],'exec',dont_inherit=True,optimize=0),scope);return scope
def clearance(m,root_ref,peer_ref,source_ref):
 root,peer=m.doc(root_ref),m.doc(peer_ref)
 need(root['issuer']=='root'and root['independent_source_review']==peer_ref,'exact root/peer component review join')
 for record in (root,peer):
  need(record['source_review_passed']is True and record['blocking_findings']==[]and record['checked_files'].get(source_ref['path'])==source_ref['sha256'],'exact reviewed component source')
  need(all(record[k]is False for k in FALSE),'component review has no operational authority')
 return root

def validate_binding(m,params,binder):
 obs,docs,pins,total=binder['source_observation'](m,params['source_observation'])
 binding=m.doc(params['binding']);history=m.doc(params['selected_history'])
 fixed={name:m.doc(value)for name,value in binder['FIXED'].items()}
 jobs,leaders,controls=binder['derive_history'](fixed['base'],fixed['old_history'],fixed['prefix'],fixed['vectors'],fixed['prefix_peer'])
 representation=binder['parts_representation'](fixed['base'],fixed['parts'],fixed['verification'],fixed['preservation'],fixed['decoder_receipt'],pins,docs['stat_census']['rows'])
 expected=copy.deepcopy(fixed['base']);expected.update(recorded_utc=binding['recorded_utc'],input_refs=pins,post_disposition_jobs=jobs,all_known_control_pids=controls,archive_representation=representation)
 need(same(binding,expected),'exact held five-field binding relation; no added/pruned inputs')
 need(history['binding']==params['binding']and history['source_observation']==params['source_observation']and same(history['jobs'],jobs)and same(history['leaders'],leaders)and same(history['control_pids'],controls),'exact held companion vectors and binding/observation joins')
 need(history['schema']=='persistent_string_promotion_v13_actual_history_metadata_selection_v1'and history['leader_count']==704 and history['control_count']==68,'exact companion schema/census')
 for key in ('source_history_support','source_vectors_support','source_peer'):
  expected_ref=binder['FIXED'][{'source_history_support':'prefix','source_vectors_support':'vectors','source_peer':'prefix_peer'}[key]]
  need(history[key]==expected_ref,'exact history support descriptor '+key)
 need(history['post_disposition_sessions']==sorted(x for x in binder['SESSIONS']if x is not None),'complete positive sessions')
 need(all(history[k]is False for k in ('root_history_issued','complete_for_future_admission','future_prepared_history_same_hash_as_support_claimed','actual_prepare_executed','selected_payload_contents_read','current_process_absence_observed',*FALSE)),'held companion grants no runtime/history authority')
 stamp=binder['utc'](binding['recorded_utc'])
 for record in (obs,docs['provenance'],fixed['prefix'],fixed['prefix_peer']):need(binder['utc'](record['recorded_utc'])<=stamp,'binding follows completed source observation/support')
 return binding,history,pins,total,stamp

def derive_templates(source_ref,binding_ref,dependencies,paths,command,request,terminal,acceptance):
 old_command,old_request,old_terminal,old_acceptance=copy.deepcopy((command,request,terminal,acceptance))
 command,request,terminal,acceptance=copy.deepcopy((command,request,terminal,acceptance))
 need(len(command['argv'])==9 and command['argv'][8]is None and command['argv'][5:8]==[BASELINES['capture']['path'],BASELINES['capture']['sha256'],BASELINES['capture']['sha256']],'exact baseline nine-argument inert handoff')
 need(all(command[k]is None for k in ('actual_command_request','actual_root_request','actual_tool_terminal_collection')),'command remains unissued')
 command['argv'][5:8]=[source_ref['path'],source_ref['sha256'],source_ref['sha256']];command['root_request_path']=paths['REQUEST']
 request.update(source=source_ref,binding=binding_ref,materializer=dependencies['materializer'],materializer_root_source_review=dependencies['materializer_root_review'],runner_root_source_review={'path':paths['RUNNER_REVIEW'],'sha256':None})
 need(request['issued_utc']is None and request['runner_root_source_review']['sha256']is None,'late request issuance and root review hash stay NULL')
 terminal.update(collection_path=ROOT_LAUNCH+'/tool-terminal-collection.json',outcome_path=paths['ATTEMPT']+'/outcome.json')
 need(terminal['poll_fields']==['tool','arguments','tool_result','recorded_utc']and len(terminal['collection_fields'])==11,'exact full11 terminal collection and timed polls')
 acceptance.update(future_record_path=ACCEPTANCE,history_path=paths['DEST']+'/post-disposition-history.json',preparation_result_path=paths['DEST']+'/preparation-result.json',tool_terminal_collection_path=ROOT_LAUNCH+'/tool-terminal-collection.json')
 need(acceptance['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'and len(acceptance['exact_fields'])==24,'unchanged actual-acceptance schema')
 for value in (command,request,terminal,acceptance):need(value['proof_acceptance']is value['full_port_complete']is False,'held controls grant no proof authority')
 allowed=[(old_command,command,{'argv','root_request_path'}),(old_request,request,{'source','binding','materializer','materializer_root_source_review','runner_root_source_review'}),(old_terminal,terminal,{'collection_path','outcome_path'}),(old_acceptance,acceptance,{'future_record_path','history_path','preparation_result_path','tool_terminal_collection_path'})]
 for old,new,changed in allowed:need(set(old)==set(new)and all(same(old[k],new[k])for k in old.keys()-changed),'all other template fields type-exactly conserved')
 need(same(old_command['argv'][:5],command['argv'][:5])and command['argv'][-1]is None,'exact interpreter/loader and request hash placeholder')
 return command,request,terminal,acceptance

def build_packet(parameters,authenticated_metadata):
 need(type(parameters)is dict and set(parameters)=={'schema','source_observation','binding','selected_history','binding_builder_root_review',*FALSE},'closed held capture packet parameters')
 need(parameters['schema']=='promotion_v13_held_capture_packet_parameters_v1'and all(parameters[k]is False for k in FALSE),'source-only parameter authority')
 for key in ('source_observation','binding','selected_history','binding_builder_root_review'):descriptor(parameters[key])
 need(parameters['binding']['path']==D+'/boundary-bindings.draft.json'and parameters['selected_history']['path']==D+'/history-selection.json','exact future selected binding/companion destinations')
 # The exact fixed pure binder module supplies the already reviewed bounded
 # metadata reader and source-observation/history/representation predicates.
 need(type(authenticated_metadata)is dict,'explicit immutable source buffers')
 binder_raw=authenticated_metadata.get(FIXED['binder']['path']);need(type(binder_raw)is bytes and digest(binder_raw)==FIXED['binder']['sha256'],'exact fixed binder02 source')
 scope={'__name__':'_held_binder_validation','__file__':FIXED['binder']['path']};exec(compile(binder_raw,FIXED['binder']['path'],'exec',dont_inherit=True,optimize=0),scope)
 m=scope['AuthenticatedMetadata'](authenticated_metadata);m.raw(FIXED['binder'])
 binder_root=clearance(m,parameters['binding_builder_root_review'],FIXED['binder_peer'],FIXED['binder'])
 binding,history,pins,total,stamp=validate_binding(m,parameters,scope)
 need(scope['utc'](binder_root['recorded_utc'])<=stamp,'binding follows reviewed binder source')
 clearance(m,FIXED['downstream_root'],FIXED['downstream_peer'],FIXED['downstream'])
 clearance(m,FIXED['core2_root'],FIXED['core2_peer'],FIXED['core2'])
 downstream=loader(m,FIXED['downstream']);core2=loader(m,FIXED['core2'])
 p=m.doc(FIXED['known_parameters']);paths=m.doc(FIXED['path_proposal'])['paths']
 p['dependencies']['physical_selection']=parameters['binding'];p['paths']=copy.deepcopy(paths);p['physical_selection_count']=len(pins);p['physical_selection_bytes']=total
 need(paths['capture']['SELF']==CAPTURE+'/prepare.py'and paths['capture']['BINDING']==parameters['binding']['path'],'authoritative root capture paths')
 need(paths['boundary']['ROOT_PREPARATION_ACCEPTANCE']==ACCEPTANCE,'authoritative root acceptance path')
 deps=p['dependencies']
 for key in ('materializer','materializer_root_review','materializer_peer_review','summary_root_review','summary_peer_review'):m.raw(deps[key])
 for implementation in (deps['materializer'],deps['materializer_root_review'],downstream['SUMMARY_SOURCE'],downstream['POLICY']):
  need(pins.get(implementation['path'])==implementation['sha256'],'runtime capture summary/materializer control remains selected')
 components={name:m.raw(FIXED[name])for name in downstream['COMPONENT_SHA']}
 capture,source_conservation=downstream['build_role']('capture',m.raw(BASELINES['capture']),components,p)
 source_ref=ref(paths['capture']['SELF'],capture)
 templates=derive_templates(source_ref,parameters['binding'],deps,paths['capture'],*[m.doc(BASELINES[k])for k in ('command','request','terminal','acceptance')])
 command,request,terminal,acceptance=templates
 files={source_ref['path']:capture,CAPTURE+'/command-template.json':encode(command),CAPTURE+'/root-request-template.json':encode(request),CAPTURE+'/terminal-collection-contract.json':encode(terminal),ACCEPTANCE_CONTRACT:encode(acceptance)}
 refs={path:ref(path,raw)for path,raw in files.items()}
 core_parameters={'schema':'promotion_v13_core_metadata_consumer_parameters_v1','paths':{'root_launch':ROOT_LAUNCH,'attempt':paths['capture']['ATTEMPT'],'capture_source_directory':CAPTURE,'destination':paths['capture']['DEST'],'request':paths['capture']['REQUEST'],'binding':parameters['binding']['path'],'selected_history':parameters['selected_history']['path'],'acceptance_contract':ACCEPTANCE_CONTRACT,'acceptance_output':ACCEPTANCE},'descriptors':{'capture_source':source_ref,'command_template':refs[CAPTURE+'/command-template.json'],'terminal_contract':refs[CAPTURE+'/terminal-collection-contract.json'],'binding':parameters['binding'],'selected_history':parameters['selected_history'],'acceptance_contract':refs[ACCEPTANCE_CONTRACT]},'input_count':len(pins),'input_bytes':total,**FALSE}
 core_metadata={**authenticated_metadata,**files}
 confirmer,acceptance_conservation=core2['build_consumer']('preparation',m.raw(BASELINES['confirmer']),m.raw(FIXED['core2_fragment']),core_parameters,core_metadata)
 files[CAPTURE+'/acceptance/confirm-preparation.candidate.py']=confirmer
 need(len(files)==6 and all(type(raw)is bytes and len(raw)<=16*2**20 for raw in files.values()),'six bounded held source/control outputs')
 return files,{'schema':'promotion_v13_held_capture_packet_conservation_v1','parameters':copy.deepcopy(parameters),'source_observation':parameters['source_observation'],'binding':parameters['binding'],'selected_history':parameters['selected_history'],'source':source_ref,'files':{path:ref(path,raw)for path,raw in sorted(files.items())},'checked_metadata_files':dict(sorted(m.checked.items())),'capture_parameters':p,'acceptance_parameters':core_parameters,'capture_conservation':source_conservation,'acceptance_conservation':acceptance_conservation,'template_changes':{'command':['argv[5:8]','root_request_path'],'request':['source','binding','materializer','materializer_root_source_review','runner_root_source_review.path'],'terminal':['collection_path','outcome_path'],'acceptance':['future_record_path','history_path','preparation_result_path','tool_terminal_collection_path']},'exact_baseline_interpreter_loader_preserved':True,'full11_terminal_contract_preserved':True,'late_runner_review_sha_and_issued_time_still_null':True,'actual_command_request_and_request_hash_still_null':True,'future_confirmer_path':ROOT_LAUNCH+'/confirm-preparation.py','binding_or_history_generation_called':False,'concrete_sources_placed':False,'actual_runtime_main_called':False,'actual_preparation_accepted':False,**FALSE}
