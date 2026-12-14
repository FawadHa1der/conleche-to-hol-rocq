"""Compare actual MAT9, held MAT9 and pure derivation; operational code never runs."""
import ast,copy,datetime,hashlib,json,math,re,sys
from pathlib import Path
I=Path(__file__).parent;Q=I.parent;E=Q.parent;C=E.parent;R=C.parent.parent
B=E/'persistent-string-promotion-v13-g7-mat9-retarget-source-v1'
A=E/'persistent-string-promotion-v13-g7-mat9-root-v1'
pins={};sizes={};checks=[]
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,h=None,size=None):
    with Path(p).open('rb')as f:b=f.read(16*2**20+1)
    assert len(b)<=16*2**20 and(h is None or sha(b)==h)and(size is None or len(b)==size),str(p)
    assert str(p)not in pins or pins[str(p)]==sha(b)
    pins[str(p)]=sha(b);sizes[str(p)]=len(b);return b
def yes(label,v):
    assert v,label
    checks.append(label)
def encode(v):return(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def ref(p):return{'path':str(p),'sha256':pins[str(p)]}
input_review=json.loads(read(I/'actual-input-review.json','735b66ddcb87c24759b842d4e2dc7b6162246a5dbff68c8cb402c187e7256f94'))
source=read(B/'build.draft03.py','d8271cb63e1a20f29b04b53b0558b36f2f939c35affd4b7932e860c0aa529585',20816)
params_raw=read(Q/'parameters.resolved.json','a6af47ac03f63dcbdce0a86e4bc485c27c5ae668190d881e5ccd144678a56043',689)
params=json.loads(params_raw)
map_raw=read(Q/'metadata-inputs.json','424302d881c662ba019dcaeb3bcdd24bd753c9f5a88ce6b51f352fd103f26e4b',2414)
input_map=json.loads(map_raw)
resolution_raw=read(Q/'resolution.json','681eed7aeed5263d6ad2365071b69b38265cc503ee9193cdd919b7345ce5ed76',11695)
resolution=json.loads(resolution_raw)
derivation_raw=read(Q/'pure-derivation.json','6f2364f98bd090ca0ecb9d8370783c83158a18c7bebeeacbd1155ed0f572b553',9174)
derivation=json.loads(derivation_raw)
held=read(Q/'materialize_boundary.held.py','3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c',62250)
generation_raw=read(A/'generation.json','5c459d6652ec3cf65eec16f7963643651f06a7ab7e56393821c71526e320a32e',5310)
generation=json.loads(generation_raw)
receipt_raw=read(A/'placement-tool-return.json','430db5c2dc61334a89568dc4ca4a1361ead00759db93db334ac7e1549dcbae8c')
receipt=json.loads(receipt_raw)
root_path=C/'persistent-string-promotion-v13-g7-mat9-builder-root-source-review-v1.json'
root=json.loads(read(root_path,'f35b6f357c354d1db358cfe2796e7711cdaba5e727e0a3697cc9cfeb1bdd90a5'))
author_receipt=json.loads(read(Q/'tool-return.json'))
canonical=Path(generation['actual_output']['path'])
actual=read(canonical,'3f5ca42afef8c951f974ffbde208ed73bb4eb373c67ea71aadbacfd4854dce2c',62250)
root_derivation=read(generation['pure_derivation']['path'],generation['pure_derivation']['sha256'],generation['pure_derivation']['bytes'])
buffers={p:read(p,row['sha256'],row['bytes'])for p,row in input_map.items()}
yes('actual ten source/metadata buffers total1330052 bytes',len(buffers)==10 and sum(map(len,buffers.values()))==1330052)
yes('parameter copies agree across author resolution root review and placement',params==root['parameters']==generation['parameters']and params['source_root']==resolution['source_root']=={k:input_review['actual_root'][k]for k in['path','sha256']}and params['source_peer']==resolution['source_peer']=={k:input_review['actual_peer'][k]for k in['path','sha256']})
yes('ten input descriptors agree across all actual source records',input_map==root['input_metadata']==generation['input_metadata']==derivation['supplied_metadata']and root['input_metadata_count']==10 and root['input_metadata_bytes']==1330052)
yes('root source/API clearance is exact selected reviewed builder',root['schema']=='promotion_v13_g7_mat9_builder_root_source_review_v1'and root['issuer']=='root'and root['source_review_passed']is True and root['blocking_findings']==[]and root['selected_builder']==generation['selected_builder']==resolution['builder']==ref(B/'build.draft03.py'))
yes('root clearances and receipt scope grant no operational authority',all(root[k]is False for k in['actual_targets_written','canonical_MAT9_source_clearance_issued','execution_authorization','runtime_admission','proof_acceptance','full_port_complete'])and all(generation[k]is False for k in['canonical_MAT9_source_clearance_issued','output_source_module_compiled_or_executed','full_capture_or_provider_or_proof_executed','execution_authorization','runtime_admission','proof_acceptance','full_port_complete']))
yes('generation joins builder root and reports one exact source placement',generation['schema']=='promotion_v13_g7_mat9_actual_source_generation_v1'and generation['issuer']=='root'and generation['builder_root_source_review']==ref(root_path)and generation['actual_source_files_written']==1 and generation['actual_source_bytes_written']==62250 and generation['six_source_descriptors_only']is True)
yes('generation root metadata census32 is descriptive here',len(root['checked_files'])==32==generation['source_review_metadata_files_rehashed'])
yes('all ten inputs and selected source are present in root checked map',all(root['checked_files'].get(p)==row['sha256']for p,row in input_map.items())and root['checked_files'].get(str(B/'build.draft03.py'))==sha(source))
yes('root and author pure derivation records are exact9174 bytes',root_derivation==derivation_raw and root['pure_derivation_report']==derivation)
yes('actual placement target descriptor joins root and pure report',generation['actual_output']==root['rederived_output_content']==derivation['candidate']=={'path':str(canonical),'sha256':sha(actual),'bytes':len(actual)})
yes('root placement actual692c56 terminal and invocation exact',receipt['tool']=='exec_command'and receipt['arguments']['cmd']=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 -I -B verification/cloud/evidence/persistent-string-promotion-v13-g7-mat9-root-v1/place.py'and receipt['arguments']['workdir']==str(R)and receipt['result']['chunk_id']=='692c56'and receipt['result']['exit_code']==0 and'session_id'not in receipt['result'])
terminal=json.loads(receipt['result']['output'])
yes('actual692c56 stdout binds generation and source hashes',terminal['source_generation']=={**ref(A/'generation.json'),'bytes':len(generation_raw)}and terminal['actual_output']==generation['actual_output']and all(terminal[k]is False for k in['runtime_admission','proof_acceptance','full_port_complete']))
yes('author actual4ebbe6 terminal and invocation exact',author_receipt['tool']=='exec_command'and author_receipt['arguments']['cmd']=='/opt/codex/runtimes/codex-primary-runtime/dependencies/python/bin/python3.12 verification/cloud/evidence/persistent-string-promotion-v13-g7-mat9-resolved-source-v1/resolve-and-hold.py'and author_receipt['arguments']['workdir']==str(R)and author_receipt['result']['chunk_id']=='4ebbe6'and author_receipt['result']['exit_code']==0 and'session_id'not in author_receipt['result'])
author_terminal=json.loads(author_receipt['result']['output'])
yes('author terminal binds resolution and all four retained outputs',author_terminal['resolution']=={**ref(Q/'resolution.json'),'bytes':len(resolution_raw)}and author_terminal['outputs']==resolution['outputs']and author_terminal['checks']==resolution['check_count']==65)
for name,path,raw in[('held_source',Q/'materialize_boundary.held.py',held),('parameters',Q/'parameters.resolved.json',params_raw),('metadata_inputs',Q/'metadata-inputs.json',map_raw),('pure_report',Q/'pure-derivation.json',derivation_raw)]:
    yes('resolved output descriptor exact '+name,resolution['outputs'][name]=={**ref(path),'bytes':len(raw)})
yes('resolution record retains source-only authority limits',resolution['schema']=='promotion_v13_g7_mat9_actual_resolved_held_source_v1'and resolution['source_derivation_passed']is True and resolution['blocking_findings']==[]and all(resolution[k]is None for k in['actual_MAT9_placement','MAT9_source_root_review','MAT9_source_peer_review'])and all(resolution[k]is False for k in['actual_MAT9_target_read_or_written','materializer_or_provider_executed','source900_or_issuance52_scan_repeated','execution_authorization','runtime_admission','proof_acceptance','full_port_complete']))
times=[datetime.datetime.fromisoformat(v)for v in[root['recorded_utc'],generation['started_utc'],generation['finished_utc']]]
yes('actual root review precedes placement with UTC chronology',all(t.utcoffset()==datetime.timedelta(0)for t in times)and times[0]<=times[1]<=times[2])

active=False;events=[]
def audit(event,args):
    if active and(event=='open'or event.startswith(('os.','subprocess.','socket.','ctypes.'))):
        events.append(event);raise AssertionError('pure builder side effect')
sys.addaudithook(audit);active=True
ns={'__name__':'independent_actual_resolved_mat9_pure_builder'}
exec(compile(source,str(B/'build.draft03.py'),'exec'),ns)
expected_map={r['path']:r['sha256']for r in ns['FIXED'].values()}|{params[k]['path']:params[k]['sha256']for k in['source_root','source_peer']}
yes('input map exactly eight fixed plus two actual canonical reviews',{p:r['sha256']for p,r in input_map.items()}==expected_map)
unchanged_buffers=dict(buffers);unchanged_params=copy.deepcopy(params)
derived=ns['build'](buffers,params)
yes('actual pure build does not modify buffers or parameters',buffers==unchanged_buffers and params==unchanged_params)
yes('actual pure output is exact canonical and independently held source',set(derived)=={'files','report'}and set(derived['files'])=={str(canonical)}and derived['files'][str(canonical)]==held==actual)
yes('entire actual pure report equals author and root records',derived['report']==derivation and encode(derived['report'])==derivation_raw)
baseline=buffers[ns['FIXED']['materializer']['path']]
old_tree,new_tree=ast.parse(baseline),ast.parse(actual)
def assignment(t,n):return next(x.value for x in t.body if isinstance(x,ast.Assign)and len(x.targets)==1 and isinstance(x.targets[0],ast.Name)and x.targets[0].id==n)
old_sources=ast.literal_eval(assignment(old_tree,'SOURCES'));new_sources=ast.literal_eval(assignment(new_tree,'SOURCES'))
yes('actual source has exact six changed descriptors among27 roles',set(old_sources)==set(new_sources)and len(new_sources)==27 and {k for k in old_sources if old_sources[k]!=new_sources[k]}==set(ns['ROLES']))
inverse=actual
for role in ns['ROLES']:
    expected=params[role]if role in['source_root','source_peer']else ns['FIXED'][role]
    yes('actual source role joins exact input descriptor '+role,new_sources[role]==(expected['path'],expected['sha256']))
    for old_value,new_value in zip(old_sources[role],new_sources[role]):
        yes('inverse descriptor literal occurs once '+role,inverse.count(new_value.encode())==1)
        inverse=inverse.replace(new_value.encode(),old_value.encode())
yes('inverse twelve literals restore whole62250B MAT8 exactly',inverse==baseline and len(actual)==len(baseline)==62250)
def definitions(t,b):return[(n.name,ast.get_source_segment(b.decode(),n))for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]
yes('all33 functions/classes remain byte identical',definitions(old_tree,baseline)==definitions(new_tree,actual)and len(definitions(old_tree,baseline))==33)
for k in['OUTPUT','HISTORY_PATH','GATE_PATH','PYTHON','PYTHON_SHA','BINDING_KEYS','FALSE']:
    yes('actual materializer constant unchanged '+k,ast.dump(assignment(old_tree,k),include_attributes=False)==ast.dump(assignment(new_tree,k),include_attributes=False))
yes('actual derivative keeps null MAT9 review and placement fields',all(derivation[k]is None for k in['actual_MAT9_placement','MAT9_source_root_review','MAT9_source_peer_review']))
yes('all pure rederivation stayed free of forbidden audit events',events==[])
active=False
read(Path(__file__))
report={'schema':'promotion_v13_g7_actual_resolved_mat9_independent_source_review_v1','source_derivation_and_placement_review_passed':True,'blocking_findings':[],
'selected_builder':ref(B/'build.draft03.py'),'source':generation['actual_output'],'held_source':resolution['outputs']['held_source'],'actual_placement_generation':{**ref(A/'generation.json'),'bytes':len(generation_raw)},'actual_placement_receipt':{**ref(A/'placement-tool-return.json'),'chunk_id':'692c56','exit_code':0},'builder_root_source_review':ref(root_path),'author_resolution':{**ref(Q/'resolution.json'),'bytes':len(resolution_raw)},'author_resolution_receipt':{**ref(Q/'tool-return.json'),'chunk_id':'4ebbe6','exit_code':0},
'parameters':ref(Q/'parameters.resolved.json'),'metadata_inputs':ref(Q/'metadata-inputs.json'),'pure_derivation':ref(Q/'pure-derivation.json'),'actual_input_review':ref(I/'actual-input-review.json'),
'checks':checks,'check_count':len(checks),'checked_files':{str(canonical):sha(actual)},'offline_audit_checked_files':dict(sorted({p:h for p,h in pins.items()if p!=str(canonical)}.items())),
'input_count':10,'input_bytes':1330052,'whole_actual_held_and_pure_source_equal':True,'whole_pure_report_equal':True,'source_roles_changed':list(ns['ROLES']),'literal_changes':12,'unchanged_roles':21,'unchanged_functions_and_classes':33,
'scope':'Concrete source content and actual metadata/receipt joins only. Separate MAT9 peer/root runtime map sufficiency is not decided by this review. The four-file root generation and complete source-issuance audit are reused as bounded metadata, not rescanned.',
'actual_MAT9_derivation_verified':True,'actual_MAT9_source_bytes_read':True,'materializer_or_provider_executed':False,'actual_target_writes':False,'canonical_MAT9_source_clearance_issued':False,'new_root_authority_issued':False,'runtime_map_sufficiency_reviewed':False,'inventory_bytes_replayed':False,'execution_authorization':False,'runtime_admission':False,'proof_credit':False,'proof_acceptance':False,'full_port_complete':False}
b=encode(report)
with(I/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review_sha256':sha(b),'checks':len(checks),'metadata_pins':len(pins),'source_sha256':sha(actual),'actual_MAT9_derivation_verified':True,'runtime_map_sufficiency_reviewed':False,'full_port_complete':False},sort_keys=True))
