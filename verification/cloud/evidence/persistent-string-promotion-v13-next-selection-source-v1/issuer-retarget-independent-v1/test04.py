"""Independent pure issuer retarget review; fictional authority is memory-only."""
import ast,copy,hashlib,json
from pathlib import Path
O=Path(__file__).parent;P=O.parent/'issuer-retarget-source-v1'
SOURCE_NAME='build.draft04.py'
SOURCE_SHA='cf9b46195fd699132167ab21993495e76c45e9a2b27d764c86ab991968a22fc6'
checked={};checks=[];rejections=[]
def read(path,h=None):
 b=Path(path).read_bytes();s=hashlib.sha256(b).hexdigest();assert len(b)<=16*2**20 and(h is None or s==h)
 checked[str(path)]=s;return b
def check(label,v):
 assert v,label
 checks.append(label)
def refuse(label,f,fragment=None):
 try:f()
 except Exception as e:
  assert fragment is None or fragment in str(e),(label,str(e),fragment)
  checks.append(label);rejections.append({'case':label,'exception':type(e).__name__,'message':str(e)});return
 raise AssertionError('unexpected acceptance '+label)
def enc(v):return(json.dumps(v,sort_keys=True,indent=2)+'\n').encode()
def ref(p,b):return {'path':str(p),'sha256':hashlib.sha256(b).hexdigest()}
raw=read(P/SOURCE_NAME,SOURCE_SHA)
old03=read(P/'build.draft03.py','f8d1dbbc4c65b3833eb0bbd203f33b3e5427733c5d127ea752fb4658b8d20ab2')
expected=old03.decode()
anchor=" root=m.doc(root_ref);peer=m.doc(peer_ref)\n"
extra=" need(root['schema']=='persistent_string_promotion_boundary_preparation_root_source_review_v10'and peer['schema']=='promotion_v13_actual_retry_capture_packet_independent_source_review_v1','exact current root/peer review schemas')\n need(peer['source_generation']==FIXED['generation']and peer['source']==report['pending_control_parameters']['descriptors']['source']and peer['command_template']==report['pending_control_parameters']['descriptors']['command_template'],'exact retry peer generation/source/command joins')\n"
assert expected.count(anchor)==1
expected=expected.replace(anchor,anchor+extra).replace("peer['proposed_runtime_checked_files']","peer['checked_files']").replace("root['separate_required_runtime_data_inputs']==report['separate_required_runtime_data_inputs']","root['separate_required_runtime_data_inputs']==peer['separate_direct_authenticated_runtime_inputs']==report['separate_required_runtime_data_inputs']")
check('04 exact explicit schema/maps/joins delta only',expected==raw.decode())
n={'__name__':'_independent_pure_issuer_successor'};exec(compile(raw,str(P/SOURCE_NAME),'exec'),n)
meta_record=json.loads(read(P/'pending-metadata.json'));metadata={p:read(p,h)for p,h in meta_record['input_refs'].items()}
files,report=n['build_pending'](metadata)
candidate=files['issuer_source'];adapted=files['adapter_source']
check('pending issuer exact held bytes',candidate==read(P/'issue-request.pending.py','5cac0fe823ab1345f7a27df315d1d77719a7ab2b76edba64ae4de7a5d92eb93b')and len(candidate)==3546)
check('adapted adapter exact held bytes',adapted==read(P/'adapter.proposal-v2.held.py','cd27bc23f77f5e346f904da3b22c510dd97007e077da3c6c6c95d2e63d1d3791'))
check('pending exact22 read map unchanged',len(report['checked_source_metadata'])==22 and report['checked_source_metadata']==meta_record['input_refs'])
check('pending exact10 runtime source and two separate data pins',len(report['runtime_checked_files'])==10 and len(report['separate_required_runtime_data_inputs'])==2)
check('source data excluded from pending read domain',not(set(report['separate_required_runtime_data_inputs'])&set(report['checked_source_metadata'])))
check('pending root review remains null',report['pending_control_parameters']['descriptors']['root_source_review']=={'path':n['REVIEW'],'sha256':None})
for key in [*n['FALSE'],'issuer_imported_or_executed','actual_request_issued','actual_target_writes','runtime_admission']:
 check('pending false authority '+key,report[key]is False)
baseline=metadata[n['FIXED']['baseline']['path']];adapter=metadata[n['FIXED']['adapter']['path']]
mapping=json.loads(read(O/'preflight.json','5a70c0e0c5191dc784ab916191ec225fc650326b9511890793dd430eca325b15'))['baseline_six_literal_mapping']
tree=ast.parse(baseline);offsets=[0]
for line in baseline.splitlines(keepends=True):offsets.append(offsets[-1]+len(line))
edits=[];counts={k:0 for k in mapping}
for node in ast.walk(tree):
 if isinstance(node,ast.Constant)and type(node.value)is str and node.value in mapping:
  counts[node.value]+=1;edits.append((offsets[node.lineno-1]+node.col_offset,offsets[node.end_lineno-1]+node.end_col_offset,repr(mapping[node.value]).encode()))
expected=baseline
for start,end,value in sorted(edits,reverse=True):expected=expected[:start]+value+expected[end:]
check('independent complete byte reconstruction uses exactsix literals',expected==candidate and counts=={k:1 for k in mapping})
for name in ['read','save']:
 a=next(x for x in ast.parse(baseline).body if isinstance(x,ast.FunctionDef)and x.name==name)
 b=next(x for x in ast.parse(candidate).body if isinstance(x,ast.FunctionDef)and x.name==name)
 check('full issuer helper bytes conserved '+name,ast.get_source_segment(baseline.decode(),a)==ast.get_source_segment(candidate.decode(),b))
atree=ast.parse(adapter);anode=next(x for x in atree.body if isinstance(x,ast.Assign)and len(x.targets)==1 and isinstance(x.targets[0],ast.Name)and x.targets[0].id=='PROPOSAL').value
lines=adapter.splitlines(keepends=True);start=sum(map(len,lines[:anode.lineno-1]))+anode.col_offset;end=sum(map(len,lines[:anode.end_lineno-1]))+anode.end_col_offset
check('independent exact PROPOSAL-only adapter byte reconstruction',adapted==adapter[:start]+repr(n['FIXED']['proposal']).encode()+adapter[end:])
text=candidate.decode()
for label,marker in [('resource floor',"min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30"),('explicit root review hash CLI',"p.add_argument('--root-source-review-sha256',required=True)"),('exclusive fsync writes',"with path.open('xb')as f:f.write(raw);f.flush();os.fsync(f.fileno())"),('exact9 late argv',"len(argv)==9 and argv[-1]is None"),('request remains late hash',"argv[-1]=request['sha256']"),('root review starts null',"template['runner_root_source_review']=={'path':str(review_path),'sha256':None}")]:check('issuer conserved '+label,marker in text)
check('candidate is parsed only',isinstance(ast.parse(candidate),ast.Module))

peer_path=str(O)+'/fictional-memory-only/peer.json'
def fixture(peerpath=peer_path,rootpath=None,root_change=None,peer_change=None):
 peer={'schema':'promotion_v13_actual_retry_capture_packet_independent_source_review_v1','source_generation':copy.deepcopy(n['FIXED']['generation']),'source':copy.deepcopy(report['pending_control_parameters']['descriptors']['source']),'command_template':copy.deepcopy(report['pending_control_parameters']['descriptors']['command_template']),'source_review_passed':True,'blocking_findings':[],'checked_files':copy.deepcopy(report['runtime_checked_files']),'separate_direct_authenticated_runtime_inputs':copy.deepcopy(report['separate_required_runtime_data_inputs']),**n['FALSE']}
 if peer_change:peer_change(peer)
 pb=enc(peer);pr=ref(peerpath,pb)
 root={'schema':'persistent_string_promotion_boundary_preparation_root_source_review_v10','issuer':'root','source_review_passed':True,'blocking_findings':[],'independent_source_review':pr,'source':copy.deepcopy(report['pending_control_parameters']['descriptors']['source']),'command_template':copy.deepcopy(report['pending_control_parameters']['descriptors']['command_template']),'checked_files':copy.deepcopy(report['runtime_checked_files']),'separate_required_runtime_data_inputs':copy.deepcopy(report['separate_required_runtime_data_inputs']),**n['FALSE']}
 if root_change:root_change(root)
 rb=enc(root);rr=ref(rootpath or n['REVIEW'],rb);mm=dict(metadata);mm[pr['path']]=pb;mm[rr['path']]=rb
 return {'schema':'promotion_v13_retry_issuer_review_parameters_v1','capture_root':rr,'capture_peer':pr,**n['FALSE']},mm
params,mm=fixture();actual,resolved=n['resolve_review'](params,mm)
check('fictional positive resolution preserves candidate bytes',actual==candidate)
check('resolved exact24 metadata reads and explicit root hash',len(resolved['checked_source_metadata'])==24 and resolved['mandatory_dispatch_review_sha256']==params['capture_root']['sha256'])
check('root review is no source/request hash cycle',resolved['parameters']['descriptors']['root_source_review']==params['capture_root']and resolved['candidate_sha256']==report['candidate_sha256'])
for key in [*n['FALSE'],'issuer_imported_or_executed','actual_request_issued','actual_target_writes','runtime_admission']:check('resolved false authority '+key,resolved[key]is False)
for p in report['separate_required_runtime_data_inputs']:
 pp,m=fixture(peerpath=p);refuse('04 rejects conflicting separate-input peer '+p,lambda pp=pp,m=m:n['resolve_review'](pp,m),'review paths separate')
for p in [n['LAUNCH']+'/peer.json',n['CAPTURE']+'/peer.json',n['E']+'/persistent-string-promotion-boundary-preparation-v11/peer.json',n['E']+'/persistent-string-promotion-boundary-bindings-v10/peer.json',n['REVIEW'],n['REQUEST'],*report['runtime_checked_files']]:
 pp,m=fixture(peerpath=p);refuse('forbidden peer alias '+p,lambda pp=pp,m=m:n['resolve_review'](pp,m))
for p in [str(O)+'/wrong-root.json',n['LAUNCH']+'/root.json']:
 pp,m=fixture(rootpath=p);refuse('root exact path '+p,lambda pp=pp,m=m:n['resolve_review'](pp,m),'review paths separate')
for side in ['root','peer']:
 for field,value in [('source_review_passed',False),('blocking_findings',['in-memory blocker']),('execution_authorization',True),('proof_acceptance',True),('full_port_complete',True)]:
  alter=lambda d,field=field,value=value:d.update({field:value})
  pp,m=fixture(root_change=alter if side=='root'else None,peer_change=alter if side=='peer'else None)
  refuse('source clearance rejects '+side+' '+field,lambda pp=pp,m=m:n['resolve_review'](pp,m),'actual source review no authority')
for field,value in [('issuer','peer'),('independent_source_review',{'path':peer_path,'sha256':'0'*64}),('source',{'path':n['CAPTURE']+'/prepare.py','sha256':'0'*64})]:
 pp,m=fixture(root_change=lambda d,field=field,value=value:d.update({field:value}))
 refuse('exact root join '+field,lambda pp=pp,m=m:n['resolve_review'](pp,m),'actual capture root/peer/source join')
for side,key in [('root','checked_files'),('peer','checked_files')]:
 def missing(d,key=key):d[key].pop(next(iter(d[key])))
 pp,m=fixture(root_change=missing if side=='root'else None,peer_change=missing if side=='peer'else None)
 refuse('complete10 required '+side,lambda pp=pp,m=m:n['resolve_review'](pp,m),'exact ten current capture source pins')
 def extra(d,key=key):d[key][str(O)+'/extra.json']='0'*64
 pp,m=fixture(root_change=extra if side=='root'else None,peer_change=extra if side=='peer'else None)
 refuse('exact10 excludes extras '+side,lambda pp=pp,m=m:n['resolve_review'](pp,m),'exact ten current capture source pins')
pp,m=fixture(root_change=lambda d:d.update(separate_required_runtime_data_inputs={}))
refuse('separate binding/history complete exact map',lambda:n['resolve_review'](pp,m),'same separate binding/history direct inputs')
pp,m=fixture(root_change=lambda d:d.update(command_template={'path':n['CAPTURE']+'/command-template.json','sha256':'0'*64}))
refuse('command descriptor exact join',lambda:n['resolve_review'](pp,m))
for side in ['root','peer']:
 change=lambda d:d.update(schema='wrong_historical_schema')
 pp,m=fixture(root_change=change if side=='root'else None,peer_change=change if side=='peer'else None)
 refuse('exact current schema '+side,lambda pp=pp,m=m:n['resolve_review'](pp,m),'exact current root/peer review schemas')
for field in ['source_generation','source','command_template']:
 def change(d,field=field):d[field]['sha256']='0'*64
 pp,m=fixture(peer_change=change)
 refuse('peer exact metadata join '+field,lambda pp=pp,m=m:n['resolve_review'](pp,m),'exact retry peer generation/source/command joins')
pp,m=fixture(peer_change=lambda d:d.update(separate_direct_authenticated_runtime_inputs={}))
refuse('peer separate input map complete',lambda:n['resolve_review'](pp,m),'same separate binding/history direct inputs')
def mismatch(d):d['separate_direct_authenticated_runtime_inputs'][next(iter(d['separate_direct_authenticated_runtime_inputs']))]='0'*64
pp,m=fixture(peer_change=mismatch)
refuse('peer separate input map exact hashes',lambda:n['resolve_review'](pp,m),'same separate binding/history direct inputs')
def fallback(d):d['proposed_runtime_checked_files']=d.pop('checked_files')
pp,m=fixture(peer_change=fallback)
refuse('old proposed-runtime field alone has no fallback',lambda:n['resolve_review'](pp,m))
for key in params:
 pp=copy.deepcopy(params);del pp[key];refuse('missing closed parameter '+key,lambda pp=pp:n['resolve_review'](pp,mm),'closed actual review parameters')
for key in n['FALSE']:
 pp=copy.deepcopy(params);pp[key]=True;refuse('parameter no authority '+key,lambda pp=pp:n['resolve_review'](pp,mm),'closed actual review parameters')
for key in ['adapter','proposal','generation','baseline','old_issuer']:
 bad=dict(metadata);bad[n['FIXED'][key]['path']]+=b' '
 refuse('immutable source hash '+key,lambda bad=bad:n['build_pending'](bad),'exact metadata')
for bad in [b'{"x":0,"x":1}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":1e999}']:refuse('strict JSON '+bad.decode(),lambda bad=bad:n['strict'](bad))
for label,bad in [('mutable leaf',{'p':bytearray(b'x')}),('per leaf cap',{'p':b'x'*(16*2**20+1)}),('total cap',{str(i):b'x'*(16*2**20)for i in range(9)})]:refuse('immutable metadata '+label,lambda bad=bad:n['Metadata'](bad),'bounded immutable source metadata')
for p,h in [('/tmp/foreign','0'*64),(n['C']+'/../escape','0'*64),(n['C']+'/.env','0'*64),(n['C']+'/x','A'*64)]:refuse('descriptor excludes '+p+':'+h[:1],lambda p=p,h=h:n['descriptor']({'path':p,'sha256':h}))
# The only exec is a pure adapter copy authenticated from FIXED; the candidate
# never appears in an exec/compile invocation. Preserve a source audit anchor.
calls=[x for x in ast.walk(ast.parse(raw))if isinstance(x,ast.Call)and isinstance(x.func,ast.Name)and x.func.id=='exec']
check('one exec limited to PROPOSAL-only copied pure adapter',len(calls)==1 and ast.unparse(calls[0].args[0]).startswith('compile(adapted,'))
forbidden={'open','read_bytes','read_text','write_bytes','write_text','lstat','stat','mkdir','iterdir','now','utcnow','system','Popen','main','prepare','materialize','make_provider'}
names={v.func.id if isinstance(v.func,ast.Name)else v.func.attr if isinstance(v.func,ast.Attribute)else ''for v in ast.walk(ast.parse(raw))if isinstance(v,ast.Call)}
check('generator has no IO clock provider or production entrypoints',not(names&forbidden))
result={'schema':'promotion_v13_retry_issuer_independent_source_review_v1','source_review_passed':True,'blocking_findings':[],'selected_source':ref(P/SOURCE_NAME,raw),'checks':checks,'check_count':len(checks),'rejections':rejections,'rejection_count':len(rejections),'checked_files':dict(sorted(checked.items())),'issuer_candidate_sha256':hashlib.sha256(candidate).hexdigest(),'adapted_source_sha256':hashlib.sha256(adapted).hexdigest(),'fixed_pending_metadata_count':22,'runtime_source_pin_count':10,'separate_data_pin_count':2,'resolved_fixture_metadata_count':24,'exact_six_literal_baseline_reconstruction':True,'both_02_conflicting_input_aliases_rejected':True,'fictional_root_authority_in_memory_only':True,'actual_root_clearance_resolved':False,'issuer_imported_or_executed':False,'actual_target_writes':False,'actual_request_issued':False,'runtime_admission':False,**n['FALSE']}
b=enc(result)
with(O/'review-v2.json').open('xb')as f:f.write(b)
print(json.dumps({'review_sha256':hashlib.sha256(b).hexdigest(),'checks':len(checks),'rejections':len(rejections),'source_review_passed':True,'actual_root_clearance_resolved':False,'issuer_imported_or_executed':False,'full_port_complete':False},sort_keys=True))
