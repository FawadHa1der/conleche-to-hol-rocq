"""Pure issuer-source tests; fictional reviews stay in memory; issuer is never executed."""
import ast,copy,hashlib,json
from pathlib import Path
O=Path(__file__).parent.resolve();source=O/'build.draft04.py';raw=source.read_bytes();assert hashlib.sha256(raw).hexdigest()=='cf9b46195fd699132167ab21993495e76c45e9a2b27d764c86ab991968a22fc6'
n={'__name__':'_issuer_source_tests'};exec(compile(raw,str(source),'exec'),n)
mapping=json.loads((O/'pending-metadata.json').read_bytes())['input_refs'];metadata={p:Path(p).read_bytes()for p in mapping};checks=[];negative=[]
def check(label,value):
 if not value:raise AssertionError(label)
 checks.append(label)
def rejects(label,f,contains=None):
 try:f()
 except Exception as e:
  if contains is not None and contains not in str(e):raise AssertionError((label,str(e),contains))from e
  checks.append(label);negative.append({'case':label,'exception':type(e).__name__,'message':str(e)});return
 raise AssertionError('accepted '+label)
files,report=n['build_pending'](metadata);again,report2=n['build_pending'](metadata)
check('deterministic pending source and report',files==again and report==report2)
check('same preserved22-input pending report',report==json.loads((O/'pending-source-generation.json').read_bytes())and report['checked_source_metadata']==mapping and len(mapping)==22)
check('same held candidate5cac',files['issuer_source']==(O/'issue-request.pending.py').read_bytes()and hashlib.sha256(files['issuer_source']).hexdigest()=='5cac0fe823ab1345f7a27df315d1d77719a7ab2b76edba64ae4de7a5d92eb93b')
check('same held adapted sourcecd27',files['adapter_source']==(O/'adapter.proposal-v2.held.py').read_bytes()and hashlib.sha256(files['adapter_source']).hexdigest()=='cd27bc23f77f5e346f904da3b22c510dd97007e077da3c6c6c95d2e63d1d3791')
check('root hash stays null and request unissued',report['pending_control_parameters']['descriptors']['root_source_review']=={'path':n['REVIEW'],'sha256':None}and n['strict'](metadata[n['CAPTURE']+'/root-request-template.json'])['issued_utc']is None)
check('exact10 source and2 separate data pins',len(report['runtime_checked_files'])==10 and len(report['separate_required_runtime_data_inputs'])==2 and not(set(report['runtime_checked_files'])&set(report['separate_required_runtime_data_inputs'])))
check('six output total47757',sum(report['six_source_lengths'].values())==47757)
baseline=metadata[n['FIXED']['baseline']['path']];candidate=files['issuer_source'];adapter=files['adapter_source'];oldadapter=metadata[n['FIXED']['adapter']['path']]
check('exact six single literal edits',len(report['literal_changes'])==6 and all(x['count']==1 for x in report['literal_changes']))
expected={'persistent-string-promotion-boundary-preparation-source-v8':'persistent-string-promotion-boundary-preparation-source-v10','persistent-string-promotion-boundary-preparation-root-launch-v9':'persistent-string-promotion-boundary-preparation-root-launch-v11','persistent-string-promotion-boundary-preparation-root-source-review-v8.json':'persistent-string-promotion-boundary-preparation-root-source-review-v10.json','persistent-string-promotion-boundary-preparation-root-disposition-v9.json':'persistent-string-promotion-boundary-preparation-root-disposition-v11.json','persistent-string-promotion-boundary-preparation-v9':'persistent-string-promotion-boundary-preparation-v11','persistent-string-promotion-boundary-bindings-v7':'persistent-string-promotion-boundary-bindings-v10'}
check('exact six expected mappings',{x['old']:x['new']for x in report['literal_changes']}==expected)
reconstructed=baseline
for a,b in expected.items():
 a=repr(a).encode();b=repr(b).encode();check('single baseline literal '+a.decode(),reconstructed.count(a)==1);reconstructed=reconstructed.replace(a,b)
check('independent byte reconstruction identical',candidate==reconstructed)
for baseline_raw,candidate_raw,kind in [(baseline,candidate,'issuer'),(oldadapter,adapter,'adapter')]:
 olddefs={x.name:ast.get_source_segment(baseline_raw.decode(),x)for x in ast.parse(baseline_raw).body if isinstance(x,(ast.FunctionDef,ast.ClassDef))};newdefs={x.name:ast.get_source_segment(candidate_raw.decode(),x)for x in ast.parse(candidate_raw).body if isinstance(x,(ast.FunctionDef,ast.ClassDef))}
 for name,body in olddefs.items():check(kind+' entire helper bytes '+name,newdefs[name]==body)
for text in ["min(mem['MemAvailable'],limit-used)>=11*2**30 and disk>=4*2**30","p.add_argument('--root-source-review-sha256',required=True)","with path.open('xb')as f:","os.fsync(f.fileno())","argv[-1]=request['sha256']","'yield_time_ms':1000,'max_output_tokens':12000","assert not path.exists() and not path.is_symlink()"]:check('preserved issuer check '+text,text in candidate.decode())
F=n['FALSE'];enc=n['encode'];runtime=report['runtime_checked_files'];pending=report['pending_control_parameters'];source_ref=pending['descriptors']['source']
def authority(peerpath=None,rootchange=None,peerchange=None):
 m=dict(metadata);pp=peerpath or str(O)+'/fictional-in-memory-only/peer.json';peer={'schema':'promotion_v13_actual_retry_capture_packet_independent_source_review_v1','source':source_ref,'command_template':pending['descriptors']['command_template'],'source_generation':n['FIXED']['generation'],'separate_direct_authenticated_runtime_inputs':dict(report['separate_required_runtime_data_inputs']),'source_review_passed':True,'blocking_findings':[],'checked_files':dict(runtime),'proposed_runtime_checked_files':dict(runtime),**F};peer.update(peerchange or {});b=enc(peer);pr={'path':pp,'sha256':hashlib.sha256(b).hexdigest()};m[pp]=b
 root={'schema':'persistent_string_promotion_boundary_preparation_root_source_review_v10','issuer':'root','source_review_passed':True,'blocking_findings':[],'independent_source_review':pr,'source':source_ref,'command_template':pending['descriptors']['command_template'],'checked_files':dict(runtime),'separate_required_runtime_data_inputs':dict(report['separate_required_runtime_data_inputs']),**F};root.update(rootchange or {});b=enc(root);rr={'path':n['REVIEW'],'sha256':hashlib.sha256(b).hexdigest()};m[rr['path']]=b
 return {'schema':'promotion_v13_retry_issuer_review_parameters_v1','capture_root':rr,'capture_peer':pr,**F},m
params,m=authority();resolved,verified=n['resolve_review'](params,m)
check('fictional resolved adapter gives identical pending candidate',resolved==candidate)
check('dispatch root hash remains explicit argument',verified['mandatory_dispatch_review_sha256']==params['capture_root']['sha256']and params['capture_root']['sha256']not in candidate.decode())
check('all false result authority',all(verified[k]is False for k in F)and verified['runtime_admission']is False and verified['actual_request_issued']is False and verified['issuer_imported_or_executed']is False)
params2,m2=authority(rootchange={'fictional_note':'independent arbitrary review digest'});resolved2,verified2=n['resolve_review'](params2,m2)
check('different review hash causes no candidate hash cycle',resolved2==candidate and verified2['mandatory_dispatch_review_sha256']!=verified['mandatory_dispatch_review_sha256'])
for key in params:
 bad=copy.deepcopy(params);del bad[key];rejects('missing resolved parameter '+key,lambda bad=bad:n['resolve_review'](bad,m),'closed actual review parameters')
for key in F:
 bad=copy.deepcopy(params);bad[key]=True;rejects('parameter authority '+key,lambda bad=bad:n['resolve_review'](bad,m),'closed actual review parameters')
for side in ('root','peer'):
 for field,value in [('source_review_passed',False),('blocking_findings',['fixture']),('execution_authorization',True),('proof_acceptance',True),('full_port_complete',True)]:
  p,mm=authority(rootchange={field:value}if side=='root'else None,peerchange={field:value}if side=='peer'else None);rejects('rehashed '+side+' invalid '+field,lambda p=p,mm=mm:n['resolve_review'](p,mm),'actual source review no authority')
for field,value in [('issuer','peer'),('source',{'path':source_ref['path'],'sha256':'0'*64}),('command_template',{'path':pending['descriptors']['command_template']['path'],'sha256':'0'*64}),('separate_required_runtime_data_inputs',{})]:
 p,mm=authority(rootchange={field:value});rejects('rehashed root '+field,lambda p=p,mm=mm:n['resolve_review'](p,mm))
for change in ('missing','extra','conflicting'):
 altered=dict(runtime)
 if change=='missing':altered.pop(next(iter(altered)))
 elif change=='extra':altered[n['LAUNCH']+'/issue-request.py']='0'*64
 else:altered[next(iter(altered))]='0'*64
 p,mm=authority(rootchange={'checked_files':altered},peerchange={'checked_files':altered});rejects('rehashed agreeing but invalid runtime10 '+change,lambda p=p,mm=mm:n['resolve_review'](p,mm),'exact ten current capture source pins')
for path in [n['REQUEST'],n['REVIEW'],n['LAUNCH']+'/peer.json',n['CAPTURE']+'/peer.json',n['E']+'/persistent-string-promotion-boundary-preparation-v11/peer.json',n['E']+'/persistent-string-promotion-boundary-bindings-v10/peer.json','/tmp/foreign.json',n['C']+'/../escape.json']+list(report['separate_required_runtime_data_inputs']):
 p,mm=authority(peerpath=path);rejects('rehashed peer output/foreign/data alias '+path,lambda p=p,mm=mm:n['resolve_review'](p,mm))
oldraw=(O/'build.draft02.py').read_bytes();assert hashlib.sha256(oldraw).hexdigest()=='40af8bdb9b4eda3249208b741c9f842649c81e702e6e133bae8a355e64288b41';oldn={'__name__':'_preserved_alias_fixture'};exec(compile(oldraw,str(O/'build.draft02.py'),'exec'),oldn)
for path in report['separate_required_runtime_data_inputs']:
 p,mm=authority(peerpath=path);badaccepted,_=oldn['resolve_review'](p,mm);check('preserved02 declared-data alias accepted '+path,badaccepted==candidate);rejects('selected03 rejects declared-data alias '+path,lambda p=p,mm=mm:n['resolve_review'](p,mm),'declared data inputs')
for path in mapping:
 bad=dict(metadata);bad[path]+=b' ';rejects('corrupted authenticated source '+path,lambda bad=bad:n['build_pending'](bad))
 bad=dict(metadata);del bad[path];rejects('missing authenticated source '+path,lambda bad=bad:n['build_pending'](bad))
for text in [b'{"x":1,"x":2}',b'{"x":NaN}',b'{"x":Infinity}',b'{"x":1e999}']:rejects('strict JSON '+text.decode(),lambda text=text:n['strict'](text))
for bad in [None,[],{'a':bytearray(b'x')},{'a':b'x'*(16*2**20+1)}]:rejects('bounded metadata '+str(type(bad)),lambda bad=bad:n['Metadata'](bad))
for value in [{'path':n['REVIEW'],'sha256':None},{'path':n['REVIEW'],'sha256':'F'*64},{'path':n['REVIEW'],'sha256':'0'*64,'extra':False}]:rejects('closed root descriptor '+str(value),lambda value=value:n['descriptor'](value))
calls=[v for v in ast.walk(ast.parse(raw))if isinstance(v,ast.Call)];names={v.func.attr if isinstance(v.func,ast.Attribute)else v.func.id if isinstance(v.func,ast.Name)else ''for v in calls};check('builder no I/O clock issuance or runtime calls',not(names&{'open','read_bytes','read_text','write_bytes','write_text','stat','lstat','mkdir','now','utcnow','main','prepare','materialize','create_owner','make_provider'}))
executions=[v for v in calls if isinstance(v.func,ast.Name)and v.func.id=='exec'];check('only compiled pure adapted module executed',len(executions)==1 and isinstance(executions[0].args[0],ast.Call)and executions[0].args[0].args[0].id=='adapted')
for field,value in [('schema','old-peer-schema'),('source_generation',{'path':n['FIXED']['generation']['path'],'sha256':'0'*64}),('source',{'path':source_ref['path'],'sha256':'0'*64}),('command_template',{'path':pending['descriptors']['command_template']['path'],'sha256':'0'*64}),('separate_direct_authenticated_runtime_inputs',{})]:
 p,mm=authority(peerchange={field:value});rejects('rehashed current peer contract '+field,lambda p=p,mm=mm:n['resolve_review'](p,mm))
p,mm=authority(rootchange={'schema':'old-root-schema'});rejects('current root schema required',lambda:n['resolve_review'](p,mm))
p,mm=authority(peerchange={'checked_files':{}});rejects('legacy proposed map cannot replace current checked map',lambda:n['resolve_review'](p,mm),'exact ten current capture source pins')
result={'schema':'promotion_v13_retry_issuer_source_author_tests_v1','source':{'path':str(source),'sha256':hashlib.sha256(raw).hexdigest()},'candidate_sha256':hashlib.sha256(candidate).hexdigest(),'adapter_sha256':hashlib.sha256(adapter).hexdigest(),'check_count':len(checks),'checks':checks,'semantic_rejection_count':len(negative),'rejections':negative,'source_tests_passed':True,'fictional_reviews_in_memory_only':True,'issuer_imported_or_executed':False,'actual_target_writes':False,**F}
with(O/'test04-results.json').open('x')as f:json.dump(result,f,indent=2,sort_keys=True);f.write('\n')
print(json.dumps({k:v for k,v in result.items()if k not in ('checks','rejections')},sort_keys=True))
