"""Source applicability only: selected pure predicates and owned fictional records."""
import ast,copy,datetime,hashlib,json,re,stat
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-capture-v8-source-applicability-v1';O=Path(__file__).parent
checked={};checks=[]
def read(p,h=None):
 p=Path(p);s=p.lstat();assert p.is_relative_to(C)and stat.S_ISREG(s.st_mode)and s.st_size<=16*2**20;b=p.read_bytes();t=p.lstat();assert all(getattr(s,k)==getattr(t,k)for k in ('st_mode','st_uid','st_gid','st_dev','st_ino','st_nlink','st_size','st_mtime_ns','st_ctime_ns'));d=hashlib.sha256(b).hexdigest();assert h is None or d==h;assert str(p)not in checked or checked[str(p)]==d;checked[str(p)]=d;return b
def doc(p,h=None):return json.loads(read(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def check(n,v):
 assert v,n
 checks.append(n)
def reject(n,fn):
 try:fn()
 except (ValueError,KeyError,TypeError):checks.append(n)
 else:raise AssertionError(n+' accepted')
def encode(v):return(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
manifest=doc(H/'manifest.json','cefa975c6342525f5549702696990bd49d990e706647ba8841354403454f2a14')
total=0
for p,h in manifest['files'].items():total+=len(read(p,h))
check('all12 author source and metadata pins match',len(manifest['files'])==manifest['file_count']==12 and total==manifest['total_bytes']==187286)
author=doc(H/'source-applicability.json','923b00cc3c0a2d1184459d88e4282e20b68c70ee16f9801dc1338a922bf8ae07');freeze=doc(H/'freeze.json','72dc905376aa4bf6ac042171001c77b7cacdc35c9af6725ac6fc3f66b5d1e9dd')
check('author record and freeze remain historical pending reviews',freeze['record']==ref(H/'source-applicability.json')and freeze['manifest']==ref(H/'manifest.json')and author['independent_source_applicability_review_pending']is True and author['root_source_applicability_clearance_pending']is True and freeze['independent_root_applicability_clearance_pending']is True)
oldref=author['historical_acceptance_contract'];newref=author['selected_acceptance_contract'];old=doc(oldref['path'],oldref['sha256']);new=doc(newref['path'],newref['sha256'])
check('exact selected V8 descriptor and historical V7 descriptor',oldref['sha256']=='f283b7bcb1758d04bdf91f05b6483842cce416a0492d85058abd04c99a2b4e0c'and newref['sha256']=='1a115ef74dc468cf4032004c5cb49a23b790a8990188e2264bb937fc329b8a3d')
check('contract only one collection path field changes',set(old)==set(new)and [k for k in old if old[k]!=new[k]]==author['changed_contract_fields']==['tool_terminal_collection_path'])
check('explicit V7 to V8 collection routing',old['tool_terminal_collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v7/tool-terminal-collection.json')and new['tool_terminal_collection_path']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v8/tool-terminal-collection.json'))
check('acceptance V6 result history fields and V2 schema conserved',new['future_record_path']==str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v6.json')and new['future_record_schema']=='persistent_string_promotion_boundary_preparation_root_actual_acceptance_v2'and new['history_path']==str(E/'persistent-string-promotion-boundary-bindings-v6/post-disposition-history.json')and new['preparation_result_path']==str(E/'persistent-string-promotion-boundary-bindings-v6/preparation-result.json'))
sources={k:read(v['path'],v['sha256']).decode()for k,v in author['sources'].items()};roots={k:doc(v['path'],v['sha256'])for k,v in author['immutable_root_source_reviews'].items()}
for key in ('writer','collector','post'):
 root=roots[key+'_root'];sr=author['sources'][key]
 check('immutable '+key+' root binds source without authority',root['source']==sr and root['checked_files'][sr['path']]==sr['sha256']and root['source_review_passed']is True and root['blocking_findings']==[]and all(root[k]is False for k in ('execution_authorization','proof_acceptance','full_port_complete')))
 strings={n.value for n in ast.walk(ast.parse(sources[key]))if isinstance(n,ast.Constant)and type(n.value)is str}
 check(key+' never consumes external contract selector',not ({'current_acceptance_contract',oldref['path'],oldref['sha256'],newref['path'],newref['sha256']} & strings))
for key in ('writer_root','collector_root'):check(key+' current contract field stays historical V7',roots[key]['current_acceptance_contract']==oldref)
check('future explicit applicability closure is mandatory in author record',author['future_driver_root_review_and_capsule_must_bind_applicability_record_and_independent_root_clearance']is True and author['operational_sources_consume_external_contract_selection_field']is False)

def selected(source,names,assignments=False,namespace=None):
 tree=ast.parse(source);functions=[n for n in tree.body if isinstance(n,ast.FunctionDef)and n.name in names];assert {n.name for n in functions}==set(names)
 nodes=([n for n in tree.body if isinstance(n,ast.Assign)]if assignments else [])+functions
 ns={'Path':Path,'re':re,'json':json,'datetime':datetime};ns.update(namespace or {})
 exec(compile(ast.Module(body=nodes,type_ignores=[]),'<selected pure source predicates>','exec'),ns)
 assert 'main'not in ns and 'read_leaf'not in ns and 'scan'not in ns
 return ns
w=selected(sources['writer'],{'need','exact','ref','descriptor','no_proof','map_ref','source_review','validate_attestations'},True)
c=selected(sources['collector'],{'need','reference','validate_activation'},True)
recovery_path=E/'persistent-string-promotion-recovery-gate-source-v10/recovery_operational_v10.py';recovery=read(recovery_path,'424a4e0f78b1c93a16caa74087af226ab4819a2df175763dfd1c9c3ff2ff3685').decode()
r=selected(recovery,{'need','exact','same','utc','ref','flags'},False,{'Path':PurePosixPath})
check('only pure writer8 collector3 recovery6 definitions selected',all(k not in w and k not in c for k in ('main','read_leaf','preflight','load_materializer','capture','scan')))
check('unchanged operational V6 paths agree with selected contract',str(w['PREPARATION_ACCEPTANCE'])==new['future_record_path']and str(w['HISTORY'])==new['history_path']and str(c['PREPARED'])==new['preparation_result_path']and str(c['HISTORY'])==new['history_path']and set(w['PREPARATION_ACCEPTANCE_FIELDS'].split())==set(new['exact_fields']))
def fictional(path,label):return {'path':str(path),'sha256':hashlib.sha256(('independent-owned-fixture:'+label).encode()).hexdigest()}
required={author['sources']['writer']['path']:author['sources']['writer']['sha256'],str(w['MATERIALIZER']):w['MATERIALIZER_SHA'],str(w['MATERIALIZER_REVIEW']):w['MATERIALIZER_REVIEW_SHA']}
source_review={'issuer':'root','source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False,'checked_files':dict(required),'current_acceptance_contract':newref}
before=copy.deepcopy(source_review);w['source_review'](source_review,required,'independent fixture');check('writer accepts unchanged exact pins with explicit V8 metadata',source_review==before)
historical=copy.deepcopy(source_review);historical['current_acceptance_contract']=oldref;w['source_review'](historical,required,'historical fixture');check('source predicate does not reinterpret historical contract metadata',historical['current_acceptance_contract']==oldref)
for key in required:
 bad=copy.deepcopy(source_review);bad['checked_files'].pop(key);reject('writer requires source pin '+key,lambda bad=bad:w['source_review'](bad,required,'fixture'))
for key,value in [('source_review_passed',1),('blocking_findings',['fixture']),('proof_acceptance',0),('full_port_complete',True)]:
 bad=copy.deepcopy(source_review);bad[key]=value;reject('writer source review rejects '+key,lambda bad=bad:w['source_review'](bad,required,'fixture'))
prepared={'history_ref':fictional(new['history_path'],'history')};request={'capsule':fictional(w['CAPSULE'],'capsule'),'independent_boundary_review':fictional(w['REPORT'],'report')};capsule={'original_preparation':fictional(new['preparation_result_path'],'prepared'),'preparation_collection':fictional(new['tool_terminal_collection_path'],'captureV8')}
acceptance={k:False for k in w['PREPARATION_ACCEPTANCE_FIELDS'].split()};acceptance.update(schema=new['future_record_schema'],issuer='root',recorded_utc='2030-01-01T00:00:00+00:00',preparation_result=capsule['original_preparation'],history=prepared['history_ref'],tool_terminal_collection=capsule['preparation_collection'],actual_tool_session=None,actual_tool_terminal_exit_code=0,input_count=2,input_bytes_per_pass=13,complete_input_count_with_history=3)
for k in new['required_true_fields']:acceptance[k]=True
acceptance['checked_files']={v['path']:v['sha256']for v in (acceptance['preparation_result'],acceptance['history'],acceptance['tool_terminal_collection'])}
boundary={'schema':'persistent_string_promotion_final_boundary_root_terminal_acceptance_v1','issuer':'root','recorded_utc':'2030-01-01T00:00:00+00:00','capsule':request['capsule'],'independent_boundary_review':request['independent_boundary_review'],'tool_terminal_collection':fictional(w['BOUNDARY_COLLECTION'],'boundary'),'actual_tool_terminal_reviewed':True,'actual_boundary_terminal_accepted':True,'proof_acceptance':False,'full_port_complete':False}
before=copy.deepcopy((request,capsule,prepared,acceptance,boundary));w['validate_attestations'](request,capsule,prepared,acceptance,boundary);check('writer accepts owned fictional V8 and leaves all inputs unchanged',before==(request,capsule,prepared,acceptance,boundary))
for key,value in [('tool_terminal_collection',fictional(old['tool_terminal_collection_path'],'old')),('history',fictional(new['history_path'],'mismatch')),('preparation_result',fictional(new['preparation_result_path'],'mismatch')),('actual_tool_terminal_exit_code',True),('actual_tool_terminal_exit_code',0.0),('actual_tool_terminal_exit_code',1),('actual_tool_session',True),('actual_tool_session',1.0),('actual_tool_session',0),('actual_full_preparation_accepted',1),('proof_acceptance',0),('full_port_complete',True)]:
 bad=copy.deepcopy(acceptance);bad[key]=value;reject('writer attestation rejects '+key+' '+repr(value),lambda bad=bad:w['validate_attestations'](request,capsule,prepared,bad,boundary))
for field in ('preparation_result','history','tool_terminal_collection'):
 bad=copy.deepcopy(acceptance);bad['checked_files'].pop(bad[field]['path']);reject('writer exact checked evidence requires '+field,lambda bad=bad:w['validate_attestations'](request,capsule,prepared,bad,boundary))
bad=copy.deepcopy(boundary);bad['actual_boundary_terminal_accepted']=1;reject('writer boundary attestation requires primitive true',lambda:w['validate_attestations'](request,capsule,prepared,acceptance,bad))

collector_required={author['sources']['collector']['path']:author['sources']['collector']['sha256'],**c['SOURCE_PINS']}
activation={'schema':'persistent_string_promotion_final_absence_root_disposition_v1','issuer':'root','issued_utc':'2030-01-01T00:00:00+00:00','source':author['sources']['collector'],'root_source_review':fictional(c['ROOT_REVIEW'],'collector-root'),'prepared_result':fictional(c['PREPARED'],'prepared'),'actual_preparation_accepted':True,'no_intervening_command_jobs':True,'proof_acceptance':False,'full_port_complete':False}
collector_review={'source_review_passed':True,'blocking_findings':[],'proof_acceptance':False,'full_port_complete':False,'checked_files':collector_required,'current_acceptance_contract':newref}
now=datetime.datetime(2030,1,1,tzinfo=datetime.timezone.utc)
def call_activation(value,review=collector_review,clock=now):
 calls=[]
 def mock_read(path,digest):
  assert str(path)==activation['root_source_review']['path']and digest==activation['root_source_review']['sha256'];calls.append((str(path),digest));return encode(review)
 result=c['validate_activation'](value,author['sources']['collector']['sha256'],mock_read,json.loads,r,clock)
 assert len(calls)==1;return result
before=copy.deepcopy((activation,collector_review));check('collector accepts explicit owned V8 root metadata and exact preparedV6',call_activation(activation)==activation['prepared_result']and before==(activation,collector_review))
historical=copy.deepcopy(collector_review);historical['current_acceptance_contract']=oldref;check('collector also preserves historical source metadata semantics',call_activation(activation,historical)==activation['prepared_result'])
for key,value in [('prepared_result',fictional(E/'persistent-string-promotion-boundary-bindings-v5/preparation-result.json','old')),('actual_preparation_accepted',False),('actual_preparation_accepted',1),('no_intervening_command_jobs',False),('no_intervening_command_jobs',1),('issued_utc','2029-12-31T23:57:59+00:00'),('issued_utc','2030-01-01T00:00:01+00:00'),('proof_acceptance',0),('full_port_complete',True)]:
 bad=copy.deepcopy(activation);bad[key]=value;reject('collector activation rejects '+key+' '+repr(value),lambda bad=bad:call_activation(bad))
check('collector120 second freshness boundary retained',call_activation(activation,clock=now+datetime.timedelta(seconds=120))==activation['prepared_result'])
reject('collector121 second expiry retained',lambda:call_activation(activation,clock=now+datetime.timedelta(seconds=121)))
for key in collector_required:
 bad=copy.deepcopy(collector_review);bad['checked_files'].pop(key);reject('collector requires exact source pin '+key,lambda bad=bad:call_activation(activation,bad))
for key,value in [('source_review_passed',1),('blocking_findings',[1]),('proof_acceptance',0)]:
 bad=copy.deepcopy(collector_review);bad[key]=value;reject('collector root source metadata rejects '+key,lambda bad=bad:call_activation(activation,bad))
posttree=ast.parse(sources['post']);check('post source preserved ancillary source check only',roots['post_root']['source']==author['sources']['post']and not any(isinstance(n,ast.Constant)and n.value=='current_acceptance_contract'for n in ast.walk(posttree)))
tr=doc(H/'applicability-checks-tool-return.json');result=tr['tool_result'];output=json.loads(result['output'])
check('retained author60 check command and terminal verified',tr['tool']=='exec_command'and tr['arguments']['workdir']==str(R)and result['chunk_id']=='e2daf4'and result['exit_code']==0 and 'session_id'not in result and output['record']==ref(H/'source-applicability.json')and output['checks_passed']==author['checks_passed']==len(author['checks'])==60 and output['checked_files']==len(author['checked_files'])==10)
check('all author and contract records retain false authority',all(d[k]is False for d in (author,freeze,manifest,old,new)for k in ('execution_authorization','proof_acceptance','full_port_complete')))
read(__file__)
out={'schema':'promotion_capture_v8_independent_source_applicability_checks_v1','reviewer':'gen5_actual_peer_resume','checks':checks,'checks_passed':len(checks),'checked_files':checked,'source_applicability_review_passed':True,'blocking_findings':[],'author_checks_bound_not_rerun':60,'real_pure_predicates':['writer.source_review','writer.validate_attestations','collector.validate_activation'],'source_entrypoints_executed':False,'runtime_inputs_or_payloads_read':False,'actual_acceptance_or_scan_or_gate_issued':False,'execution_authorization':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False,'scope':'Finite12-pin author packet, exact single V7-to-V8 collection path delta, immutable writer/collector/post and root descriptors, separately AST-selected actual pure predicates with independent tiny fictional metadata. External contract selection is not enforced by these runtime predicates; future driver/root/capsule must bind explicit additive author/peer/root applicability records.'}
with(O/'results.json').open('x')as f:json.dump(out,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({'checks_passed':len(checks),'checked_files':len(checked),'source_applicability_review_passed':True,'full_port_complete':False}))
