"""Independent pure MAT9 builder review. All positive root fixtures are fictional.

No root fixture, resolved parameter set, or generated MAT source is written.
"""
import ast,copy,datetime,hashlib,json,math,re,sys
from pathlib import Path
I=Path(__file__).parent;Q=I.parent;E=Q.parent
pins={};checks=[];negative={}
def sha(b):return hashlib.sha256(b).hexdigest()
def read(p,h):
    with Path(p).open('rb')as f:b=f.read(16*2**20+1)
    assert len(b)<=16*2**20 and sha(b)==h,str(p)
    pins[str(p)]=h;return b
def yes(label,v):
    assert v,label
    checks.append(label)
def no(label,call):
    try:call()
    except(ValueError,KeyError,TypeError):negative[label]=negative.get(label,0)+1
    else:raise AssertionError('accepted malformed fictional metadata: '+label)
def encode(v):return(json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
selected_sha='d8271cb63e1a20f29b04b53b0558b36f2f939c35affd4b7932e860c0aa529585'
source=read(Q/'build.draft03.py',selected_sha)
old=read(Q/'build.draft02.py','3d9d14d4a307d6d83dcafb189e141a4f048a14ba7dd6b50a0a237278fdc17e3f')
yes('selected03 source length20816',len(source)==20816)
old_text=old.decode();new_text=source.decode()
replacement1=("'actual_target_writes_by_this_review', 'canonical_source_or_provider_or_runtime_executed'","'actual_target_writes_by_this_review', 'canonical_source_clearance_issued', 'combined_source_sufficiency_passed', 'future_combined_clearance_issued'")
replacement2=("parsed.tzinfo is not None and parsed.utcoffset() is not None, 'timezone-aware source-review timestamp'","parsed.tzinfo is not None and parsed.utcoffset() == datetime.timedelta(0), 'zero-offset UTC source-review timestamp'")
expected=old_text
for a,b in[replacement1,replacement2]:
    yes('declared repair source fragment occurs once: '+a[:55],expected.count(a)==1)
    expected=expected.replace(a,b)
yes('selected03 differs only by two reviewed corrections',expected==new_text)
tree=ast.parse(source)
yes('pure builder no operational imports or entrypoint',all(isinstance(n,(ast.Import,ast.Assign,ast.FunctionDef))or isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant)and type(n.value.value)is str for n in tree.body)and[a.name for n in tree.body if isinstance(n,ast.Import)for a in n.names]==['ast','copy','datetime','hashlib','json','math','re'])
ns={'__name__':'independent_pure_mat9_builder03'}
exec(compile(tree,str(Q/'build.draft03.py'),'exec'),ns)
raw={k:read(v['path'],v['sha256'])for k,v in ns['FIXED'].items()}
held_path=E/'persistent-string-promotion-v14-combined-peer-held-v1/combined-peer.held.json'
held=read(held_path,'84dd7a0aa52e34116c5b3ada20ca52965c02149d2119d04c96521a8dd1086010')
read(I/'draft02-findings.json','4146a065f729c15305bb6e9de3de0769adde7f9349541335baffdbdb3ebe9150')
actual_peer=json.loads(held)
yes('actual held peer exact12 fields and exact19 scope entries',set(actual_peer)==ns['PEER_FIELDS']and len(actual_peer)==12 and actual_peer['scope']==ns['PEER_SCOPE']and len(actual_peer['scope'])==19)
yes('sixteen actual provenance refs match selected source including inventory',actual_peer['offline_source_review_provenance']==ns['PROVENANCE']|{'bounded_source_hash_inventory':ns['INVENTORY_REF']}and len(actual_peer['offline_source_review_provenance'])==16)
active=False;events=[]
def audit(event,args):
    if active and(event=='open'or event.startswith(('os.','subprocess.','socket.','ctypes.'))):
        events.append(event);raise AssertionError('pure builder side effect: '+event)
sys.addaudithook(audit);active=True
ns['_known'](raw)
yes('corrected03 accepts the actual pinned concrete record shape',True)
pending=ns['pending_parameters']()
yes('pending parameters contain null root and peer plus false flags',pending['source_root']is pending['source_peer']is None and all(pending[k]is False for k in['execution_authorization','runtime_admission','proof_acceptance','full_port_complete']))
original_loader=ns['_metadata']
def forbidden_loader(*args):raise AssertionError('pending params touched metadata')
ns['_metadata']=forbidden_loader
no('pending fails before metadata loader',lambda:ns['build'](object(),pending))
ns['_metadata']=original_loader
params=ns['pending_parameters']();params['source_peer']={'path':ns['PEER_PATH'],'sha256':sha(held)}
peer_time=datetime.datetime.fromisoformat(actual_peer['recorded_utc'])
root_map=dict(actual_peer['checked_files']);root_map[ns['PEER_PATH']]=sha(held)
root={'schema':'persistent_string_promotion_recovery_root_source_review_v13','issuer':'root','recorded_utc':(peer_time+datetime.timedelta(minutes=1)).isoformat(),'source_review_passed':True,'blocking_findings':[],'checked_files':root_map,'independent_source_review':dict(params['source_peer']),'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
def fixture(root_doc,peer_doc):
    peer_bytes=encode(peer_doc);root_doc=copy.deepcopy(root_doc)
    peer_ref={'path':ns['PEER_PATH'],'sha256':sha(peer_bytes)}
    root_doc['independent_source_review']=peer_ref
    root_doc['checked_files'][ns['PEER_PATH']]=sha(peer_bytes)
    root_bytes=encode(root_doc)
    p=ns['pending_parameters']();p['source_peer']=peer_ref;p['source_root']={'path':ns['ROOT_PATH'],'sha256':sha(root_bytes)}
    b={ns['FIXED'][k]['path']:v for k,v in raw.items()};b[ns['PEER_PATH']]=peer_bytes;b[ns['ROOT_PATH']]=root_bytes
    return b,p
buffers,params=fixture(root,actual_peer)
before_buffers=dict(buffers);before_params=copy.deepcopy(params)
result=ns['build'](buffers,params)
yes('fictional full positive preserves buffers and parameters',buffers==before_buffers and params==before_params)
yes('fictional full positive is deterministic',ns['build'](buffers,params)==result)
yes('output is only one held MAT9 buffer with exact report domain',set(result)=={'files','report'}and set(result['files'])=={ns['TARGET']}and type(result['files'][ns['TARGET']])is bytes)
candidate=result['files'][ns['TARGET']];baseline=raw['materializer']
old_tree,new_tree=ast.parse(baseline),ast.parse(candidate)
def assignment(t,name):return next(n.value for n in t.body if isinstance(n,ast.Assign)and len(n.targets)==1 and isinstance(n.targets[0],ast.Name)and n.targets[0].id==name)
old_sources=ast.literal_eval(assignment(old_tree,'SOURCES'));new_sources=ast.literal_eval(assignment(new_tree,'SOURCES'))
yes('exact27 source role domain preserved with six changed descriptors',set(new_sources)==set(old_sources)and len(new_sources)==27 and {k for k in old_sources if old_sources[k]!=new_sources[k]}==set(ns['ROLES']))
for role in ns['ROLES']:
    want=params[role]if role in['source_root','source_peer']else ns['FIXED'][role]
    yes('new descriptor joins expected content: '+role,new_sources[role]==(want['path'],want['sha256']))
expected_source=baseline
for role in ns['ROLES']:
    for before,after in zip(old_sources[role],new_sources[role]):
        yes('unique original descriptor replacement: '+role,expected_source.count(before.encode())==1)
        expected_source=expected_source.replace(before.encode(),after.encode())
yes('entire candidate equals exact twelve literal replacements',candidate==expected_source and len(candidate)==62250)
yes('all other module AST unchanged',ast.dump(old_tree,include_attributes=False).replace(ast.dump(assignment(old_tree,'SOURCES'),include_attributes=False),ast.dump(assignment(new_tree,'SOURCES'),include_attributes=False))==ast.dump(new_tree,include_attributes=False))
def defs(t,b):return[(n.name,ast.get_source_segment(b.decode(),n))for n in t.body if isinstance(n,(ast.FunctionDef,ast.ClassDef))]
yes('all MAT functions/classes remain byte-identical',defs(old_tree,baseline)==defs(new_tree,candidate))
for name in['OUTPUT','HISTORY_PATH','GATE_PATH','PYTHON','PYTHON_SHA','BINDING_KEYS','FALSE']:
    yes('preserved materializer constant '+name,ast.dump(assignment(old_tree,name),include_attributes=False)==ast.dump(assignment(new_tree,name),include_attributes=False))
yes('pure report901/900 closure counts preserve offline provenance separation',result['report']['root_runtime_checked_file_count']==901 and result['report']['peer_runtime_checked_file_count']==900 and result['report']['offline_provenance_recursively_selected']is result['report']['bounded_source_hash_inventory_replayed']is False)
yes('pure report does not assert MAT placement or clearance',all(result['report'][k]is None for k in['actual_MAT9_placement','MAT9_source_root_review','MAT9_source_peer_review'])and all(result['report'][k]is False for k in['proposed_target_observed_absent_or_reserved','materializer_or_provider_executed','history_or_full_capture_validated','final_physical_selection_or_memory_admitted','execution_authorization','runtime_admission','proof_acceptance','full_port_complete']))
for key in params:
    bad=copy.deepcopy(params);del bad[key]
    no('every missing parameter key',lambda p=bad:ns['build'](buffers,p))
bad=copy.deepcopy(params);bad['extra']=False
no('extra parameter key',lambda:ns['build'](buffers,bad))
for k in['execution_authorization','runtime_admission','proof_acceptance','full_port_complete']:
    bad=copy.deepcopy(params);bad[k]=True
    no('parameter authority widening',lambda p=bad:ns['build'](buffers,p))
for role in['source_root','source_peer']:
    for value in[None,{}, {'path':params[role]['path'],'sha256':None}, {'path':params[role]['path'],'sha256':'0'*63}, {'path':ns['TARGET'],'sha256':'0'*64}, {'path':params[role]['path'],'sha256':params[role]['sha256'],'bytes':1}]:
        bad=copy.deepcopy(params);bad[role]=value
        no('invalid staged role descriptor',lambda p=bad:ns['build'](buffers,p))
for p in buffers:
    bad=dict(buffers);del bad[p]
    no('every missing input buffer',lambda b=bad:ns['build'](b,params))
    bad=dict(buffers);bad[p]+=b'\n'
    no('every unauthenticated input buffer',lambda b=bad:ns['build'](b,params))
    bad=dict(buffers);bad[p]=bytearray(bad[p])
    no('every mutable input buffer',lambda b=bad:ns['build'](b,params))
for path in[ns['TARGET'],ns['INVENTORY_PATH'],str(Q/'unexpected.json')]:
    bad=dict(buffers);bad[path]=b'{}'
    no('extra output inventory or foreign input',lambda b=bad:ns['build'](b,params))
oversize=dict(buffers);oversize[ns['ROOT_PATH']]=b' '*(16*2**20+1)
no('per-leaf byte cap',lambda:ns['build'](oversize,params))
cap=ns['TOTAL_METADATA_CAP'];ns['TOTAL_METADATA_CAP']=sum(map(len,buffers.values()))-1
no('aggregate byte cap',lambda:ns['build'](buffers,params))
ns['TOTAL_METADATA_CAP']=cap
for b in[b'{"a":1,"a":2}',b'{"a":{"b":1,"b":2}}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":1e999}',b'{"x":"\xff"}',b'[]',b'null',b'{}{}',bytearray(b'{}')]:
    no('strict malformed JSON',lambda data=b:ns['strict'](data))

def call_docs(r,p):
    b,pr=fixture(r,p);return ns['build'](b,pr)
for role,doc in[('root',root),('peer',actual_peer)]:
    for field in doc:
        if role=='root'and field in['checked_files','independent_source_review']:
            # The fixture assembler needs these joins; direct clearances can
            # still test their omission without producing root files.
            rr=copy.deepcopy(root);del rr[field]
            direct=dict(raw);direct['source_root']=encode(rr);direct['source_peer']=held
            no('root omitted required field',lambda rr=direct:ns['_clearances'](rr,params,root_map,actual_peer['checked_files']))
        else:
            broken=copy.deepcopy(doc);del broken[field]
            no(role+' omitted required field',lambda d=broken,k=role:call_docs(d,actual_peer)if k=='root'else call_docs(root,d))
    broken=copy.deepcopy(doc);broken['unexpected']=False
    no(role+' extra field',lambda d=broken,k=role:call_docs(d,actual_peer)if k=='root'else call_docs(root,d))
    for field,value in[('schema','other'),('source_review_passed',1),('blocking_findings',['blocked']),('execution_authorization',True),('proof_acceptance',True),('full_port_complete',True)]:
        broken=copy.deepcopy(doc);broken[field]=value
        no(role+' clearance semantics',lambda d=broken,k=role:call_docs(d,actual_peer)if k=='root'else call_docs(root,d))
for field,value in[('reviewer',''),('reviewer',7),('scope','old string scope'),('scope',{**actual_peer['scope'],'source_file_count_authenticated':True}),('runtime_admission',True)]:
    broken=copy.deepcopy(actual_peer);broken[field]=value
    no('peer semantic shape or authority',lambda p=broken:call_docs(root,p))
for offset in[datetime.timedelta(hours=1),datetime.timedelta(hours=-4)]:
    shifted=copy.deepcopy(actual_peer);shifted['recorded_utc']=peer_time.astimezone(datetime.timezone(offset)).isoformat()
    rr=copy.deepcopy(root);rr['recorded_utc']=(peer_time+datetime.timedelta(minutes=1)).astimezone(datetime.timezone(offset)).isoformat()
    no('zeroUTC correction rejects nonzero offsets',lambda r=rr,p=shifted:call_docs(r,p))
for stamp in['not-a-time',peer_time.replace(tzinfo=None).isoformat(),None]:
    rr=copy.deepcopy(root);rr['recorded_utc']=stamp
    no('root timestamp shape',lambda r=rr:call_docs(r,actual_peer))
rr=copy.deepcopy(root);rr['recorded_utc']=(peer_time-datetime.timedelta(seconds=1)).isoformat()
no('root cannot precede peer',lambda:call_docs(rr,actual_peer))
pp=copy.deepcopy(actual_peer);pp['recorded_utc']='2000-01-01T00:00:00+00:00'
no('peer cannot precede placement',lambda:call_docs(root,pp))
for role,doc in[('root',root),('peer',actual_peer)]:
    for path in[ns['FIXED']['helper']['path'],ns['FIXED']['plan']['path'],ns['FIXED']['guard']['path'],ns['FIXED']['outer']['path']]:
        broken=copy.deepcopy(doc);del broken['checked_files'][path]
        no(role+' missing current source map leaf',lambda d=broken,k=role:call_docs(d,actual_peer)if k=='root'else call_docs(root,d))
    for path in[ns['ROOT_PATH'],ns['TARGET'],ns['PROVENANCE']['repair_source_candidate']['path'],ns['PROVENANCE']['repair_root_review']['path']]:
        broken=copy.deepcopy(doc);broken['checked_files'][path]='0'*64
        no(role+' map offline or self-cycle extra',lambda d=broken,k=role:call_docs(d,actual_peer)if k=='root'else call_docs(root,d))
for key in actual_peer['offline_source_review_provenance']:
    p=copy.deepcopy(actual_peer);del p['offline_source_review_provenance'][key]
    no('each missing provenance role',lambda pp=p:call_docs(root,pp))
    p=copy.deepcopy(actual_peer);p['offline_source_review_provenance'][key]['sha256']='0'*64
    no('each changed provenance digest',lambda pp=p:call_docs(root,pp))
p=copy.deepcopy(actual_peer);p['offline_source_review_provenance']['unexpected']={'path':ns['TARGET'],'sha256':'0'*64}
no('extra provenance role',lambda:call_docs(root,p))

baseline_result=copy.deepcopy(result)
baseline_fixed=copy.deepcopy(ns['FIXED']);baseline_provenance=copy.deepcopy(ns['PROVENANCE'])
def mutate(v):
    if type(v)is dict:
        for x in list(v.values()):mutate(x)
        v['fictional_mutation']=True
    elif type(v)is list:
        for x in list(v):mutate(x)
        v.append('fictional_mutation')
mutate(result)
yes('recursive returned-container mutation preserves subsequent build and constants',ns['build'](buffers,params)==baseline_result and ns['FIXED']==baseline_fixed and ns['PROVENANCE']==baseline_provenance)
yes('all pure execution remained free of forbidden audit events',events==[])
active=False
with Path(__file__).open('rb')as f:b=f.read(16*2**20+1)
assert len(b)<=16*2**20;pins[str(Path(__file__))]=sha(b)
report={'schema':'promotion_v13_g7_mat9_pure_builder_independent_source_review_v1','source_review_passed':True,'blocking_findings':[],
'selected_builder':{'path':str(Q/'build.draft03.py'),'sha256':selected_sha,'bytes':len(source)},'fixed_metadata_input_count':8,'resolved_metadata_input_count':10,
'checks':checks,'check_count':len(checks),'negative_case_counts':negative,'negative_case_count':sum(negative.values()),
'checked_files':{str(Q/'build.draft03.py'):selected_sha},'offline_audit_checked_files':dict(sorted({p:h for p,h in pins.items()if p!=str(Q/'build.draft03.py')}.items())),
'corrected_findings':{'concrete_review_absent_field':'Actual9ced scoped fields now accepted without altering historical review bytes.','non_UTC_clearance_timestamp':'Both positive and negative nonzero offsets now rejected; placement<=peer<=root chronology retained.'},
'source_conservation':{'baseline_bytes':62250,'held_fictional_candidate_bytes':len(candidate),'source_role_count':27,'changed_source_roles':list(ns['ROLES']),'literal_replacement_count':12,'unchanged_source_roles':21,'all_functions_and_classes_preserved':True,'destination_history_gate_preserved':True},
'pending_parameters':ns['pending_parameters'](),
'positive_fixture_scope':'Full positive builder calls used an authenticated held peer and a fictional root entirely in memory. No fictional root bytes, altered peer bytes, resolved parameters, or candidate MAT source were saved. Canonical actual future root/peer and an actual resolved MAT9 derivation have not been verified here.',
'future_actual_root_or_peer_resolved':False,'actual_MAT9_derivation_verified':False,'inventory_bytes_replayed':False,
'checked_files_scope':'Selected pure builder only; all actual source, map-audit, held-peer and test provenance remains offline audit evidence.',
'operational_code_executed':False,'actual_target_writes':False,'future_combined_clearance_issued':False,'runtime_admission':False,'execution_authorization':False,'proof_credit':False,'proof_acceptance':False,'full_port_complete':False}
b=encode(report)
with(I/'review.json').open('xb')as f:f.write(b)
print(json.dumps({'review_sha256':sha(b),'checks':len(checks),'negative_cases':sum(negative.values()),'metadata_pins':len(pins),'actual_MAT9_derivation_verified':False,'full_port_complete':False},sort_keys=True))
