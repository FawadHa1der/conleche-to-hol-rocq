"""Independent pure binder/capture builder tests; generated source is never executed."""
import ast,builtins,contextlib,copy,hashlib,io,json,os,subprocess,time
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence'
O=E/'persistent-string-promotion-v13-next-selection-source-v1'
D=E/'persistent-string-promotion-boundary-selection-v11-draft'
OUT=E/'persistent-string-promotion-v13-next-selection-staged-independent-v1/binder-capture-peer-v1'
SRC={'path':str(O/'build.draft03.py'),'sha256':'087c1d68b99a85766c0a03f0abae0d74f4e6f92575b2f3df120d132851fd9903'}
MAN={'path':str(O/'staged-source-manifest.json'),'sha256':'8f0739276eedf14b43d9142c1984a7461f570728251c2440ade6ff9044048b15'}
FRZ={'path':str(O/'staged-source-freeze.json'),'sha256':'65bed724621513f354e8f318e811b467caaeb944ad69f6e48b15f93b2e529aa6'}
ROOT={'path':str(C/'persistent-string-promotion-v13-selection-planner-root-source-review-v2.json'),'sha256':'bbdcf3cabf7161117a74dc456f8907d8f24ef26437a0156f17b6d48be38ec445'}
PEER={'path':str(D/'assembler-independent-v1/review.json'),'sha256':'29c5589cc11bd232194af8eef8c5f1725e99cc1b14195e0039881146d9ab2699'}
DRIVER={'path':str(D/'selection-resolution-source-v1/resolve.draft04.py'),'sha256':'780033058be9a5faf693717368a776219128c70451ef03b721004fde85845c0d'}
STATIC=[{'path':str(E/'persistent-string-promotion-v13-root-path-proposal-v2/paths.json'),'sha256':'55b15c2509667ad54756b9e52658a78af765204175220d85989c4dcbb7e06028'}, {'path':str(D/'configuration.pending.json'),'sha256':'de5e71e94ab02069aefc9642f0f11cbe37ea40c416f358431ac830fe10e9a865'}, {'path':str(D/'assembler-source-v1/planner.draft04.py'),'sha256':'0c95c3390961da7f48e3a834e537045e5857fa5d5e60218e5d4d471ba5cf7194'}]
reads={}
def sha(b):return hashlib.sha256(b).hexdigest()
def read(d):
 b=Path(d['path']).read_bytes();assert sha(b)==d['sha256'],d['path'];reads[d['path']]={'sha256':d['sha256'],'bytes':len(b)};return b
def enc(v):return (json.dumps(v,sort_keys=True,indent=2,allow_nan=False)+'\n').encode()
def ref(p,b):return {'path':p,'sha256':sha(b)}
manifest=json.loads(read(MAN));freeze=json.loads(read(FRZ));assert freeze['manifest']==MAN and freeze['selected_source']==SRC
assert len(manifest['checked_files'])==71
for p,h in manifest['checked_files'].items():read({'path':p,'sha256':h})
raw=read(SRC);tree=ast.parse(raw)
forbid={'open','read_bytes','read_text','write_bytes','write_text','stat','lstat','mkdir','now','utcnow','exec','eval','compile','prepare','materialize','make_provider','main'}
call_names={n.func.id if isinstance(n.func,ast.Name)else n.func.attr if isinstance(n.func,ast.Attribute)else '' for n in ast.walk(tree)if isinstance(n,ast.Call)}
assert not(call_names&forbid)
# This is the sole execution of reviewed source: load the authenticated pure builder.
n={'__name__':'_independent_pure_binder_capture_source'};exec(compile(raw,SRC['path'],'exec'),n)
base={v['path']:read(v)for v in n['FIXED'].values()}
for d in STATIC+[ROOT,PEER,DRIVER]:base[d['path']]=read(d)
F=dict(n['FALSE']);T=n['TARGETS'];dp={'schema':'promotion_v13_retry_driver_parameters_v1','planner_root':ROOT,'planner_peer':PEER,**F}
checks=[];negatives=[];guard_hits=[];calls=0
class GuardViolation(RuntimeError):pass
@contextlib.contextmanager
def guard():
 saved=[]
 def deny(*a,**kw):guard_hits.append('forbidden I/O, clock, process, or generated-code execution');raise GuardViolation(guard_hits[-1])
 original_compile=builtins.compile
 def parse_only(source,filename,mode,flags=0,dont_inherit=False,optimize=-1,**kw):
  if flags&ast.PyCF_ONLY_AST:return original_compile(source,filename,mode,flags,dont_inherit,optimize,**kw)
  return deny()
 for obj,name in [(builtins,'open'),(builtins,'exec'),(builtins,'eval'),(io,'open'),(os,'open'),(os,'stat'),(os,'lstat'),(os,'scandir'),(os,'mkdir'),(os,'remove'),(os,'rename'),(os,'readlink'),(os,'symlink'),(subprocess,'run'),(subprocess,'Popen'),(time,'time')]:
  saved.append((obj,name,getattr(obj,name)));setattr(obj,name,deny)
 saved.append((builtins,'compile',original_compile));builtins.compile=parse_only
 try:yield
 finally:
  for obj,name,original in reversed(saved):setattr(obj,name,original)
def invoke(api,params,meta):
 global calls
 before_params=copy.deepcopy(params);before={p:sha(b)for p,b in meta.items()}
 with guard():out=n[api](params,meta)
 calls+=1
 assert params==before_params and before=={p:sha(b)for p,b in meta.items()},'input mutated'
 return out
def check(label,v):
 assert v,label;checks.append(label)
def rejects(label,fn,contains=None):
 try:fn()
 except GuardViolation:raise
 except (ValueError,KeyError,TypeError,UnicodeError)as ex:
  if contains is not None:assert contains in str(ex),(label,str(ex),contains)
  negatives.append({'case':label,'exception':type(ex).__name__,'message':str(ex)});checks.append(label);return
 raise AssertionError('accepted '+label)
PREFIX=str(OUT)+'/in-memory-unissued/'
def reviews(stage,required,meta,root_changes=None,peer_changes=None,root_path=None,peer_path=None):
 # Positive-shaped test fixtures are held only in this dictionary, never placed.
 m=dict(meta);pp=peer_path or PREFIX+stage+'-peer.json';rp=root_path or PREFIX+stage+'-root.json'
 peer={'test_fixture_unissued':True,'source_review_passed':True,'blocking_findings':[],'checked_files':dict(required),**F}
 peer.update(copy.deepcopy(peer_changes or {}));pb=enc(peer);pr=ref(pp,pb);m[pp]=pb
 root={'test_fixture_unissued':True,'issuer':'root','source_review_passed':True,'blocking_findings':[],'checked_files':dict(required),'independent_source_review':pr,**F}
 root.update(copy.deepcopy(root_changes or {}));rb=enc(root);rr=ref(rp,rb);m[rp]=rb
 return rr,pr,m
rr,pr,bm=reviews('driver',{DRIVER['path']:DRIVER['sha256']},base)
bp={'schema':'promotion_v13_retry_binder_parameters_v1','driver_parameters':dp,'driver_root':rr,'driver_peer':pr,**F}
bf,br=invoke('build_binder',bp,bm);binder_ref=ref(T['binder'],bf[T['binder']]);cm=dict(bm);cm.update(bf)
rr,pr,cm=reviews('binder',{binder_ref['path']:binder_ref['sha256']},cm)
cp={'schema':'promotion_v13_retry_capture_builder_parameters_v1','binder_parameters':bp,'binder_root':rr,'binder_peer':pr,**F}
cf,cr=invoke('build_capture_builder',cp,cm)
print(json.dumps({'phase':'positive held builders passed','binder':binder_ref,'capture':ref(T['capture'],cf[T['capture']]),'fixtures_unissued':True,'generated_sources_executed':False},sort_keys=True),flush=True)
def mask(raw,slots):
 t=ast.parse(raw);lines=raw.splitlines(keepends=True);offs=[0]
 for line in lines:offs.append(offs[-1]+len(line))
 spans=[]
 for node in t.body:
  if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name)and node.targets[0].id in slots:
   v=node.value;spans.append((offs[v.lineno-1]+v.col_offset,offs[v.end_lineno-1]+v.end_col_offset,node.targets[0].id))
 assert len(spans)==len(slots)
 for a,b,name in sorted(spans,reverse=True):raw=raw[:a]+('__SLOT_'+name+'__').encode()+raw[b:]
 return raw
def literal(value,env):
 if isinstance(value,ast.Constant):return value.value
 if isinstance(value,ast.Name):return env[value.id]
 if isinstance(value,ast.Dict):return {literal(k,env):literal(v,env)for k,v in zip(value.keys,value.values)}
 if isinstance(value,(ast.List,ast.Tuple)):return [literal(v,env)for v in value.elts]
 if isinstance(value,ast.BinOp):
  a,b=literal(value.left,env),literal(value.right,env)
  if isinstance(value.op,ast.Add):return a+b
  if isinstance(value.op,ast.Div):return PurePosixPath(a)/b
 if isinstance(value,ast.Call)and isinstance(value.func,ast.Name)and len(value.args)==1 and not value.keywords:
  if value.func.id=='str':return str(literal(value.args[0],env))
  if value.func.id=='Path':return PurePosixPath(literal(value.args[0],env))
 raise AssertionError(ast.dump(value))
def assignments(raw):
 env={}
 for node in ast.parse(raw).body:
  if isinstance(node,ast.Assign)and len(node.targets)==1 and isinstance(node.targets[0],ast.Name):
   try:env[node.targets[0].id]=literal(node.value,env)
   except (KeyError,AssertionError,TypeError):pass
 return env
conservation={}
for role,api,params,meta,files,report,slots in [('binder','build_binder',bp,bm,bf,br,{'D','DRIVER'}),('capture','build_capture_builder',cp,cm,cf,cr,{'D','CAPTURE','ROOT_LAUNCH','ACCEPTANCE_CONTRACT','FIXED'})]:
 check(role+' exact singleton buffer',set(files)=={T[role]}and type(files[T[role]])is bytes)
 check(role+' exact permitted reported slots',set(report['delta']['changed_assignments'])==slots)
 old=base[n['FIXED'][role]['path']];new=files[T[role]]
 check(role+' exact bytes outside assignment value spans',mask(old,slots)==mask(new,slots))
 check(role+' other normalized AST identical',ast.dump(ast.parse(mask(old,slots)),include_attributes=False)==ast.dump(ast.parse(mask(new,slots)),include_attributes=False))
 oldtree=ast.parse(old);newtree=ast.parse(new);functions=[]
 for node in oldtree.body:
  if isinstance(node,(ast.ClassDef,ast.FunctionDef)):
   other=next(x for x in newtree.body if type(x)is type(node)and x.name==node.name)
   check(role+' function/class bytes '+node.name,ast.get_source_segment(old.decode(),node)==ast.get_source_segment(new.decode(),other));functions.append(node.name)
 again,againreport=invoke(api,params,meta);check(role+' deterministic',again==files and againreport==report)
 check(role+' no authority',all(report[k]is False for k in F)and report['root_records_issued']is False)
 conservation[role]={'slots':sorted(slots),'unchanged_function_and_class_names':functions,'other_bytes_and_AST_unchanged':True,'held_buffer':ref(T[role],new),'bytes':len(new)}
oldb=assignments(base[n['FIXED']['binder']['path']]);newb=assignments(bf[T['binder']]);oldc=assignments(base[n['FIXED']['capture']['path']]);newc=assignments(cf[T['capture']])
check('binder FIXED exact unchanged',oldb['FIXED']==newb['FIXED'])
check('binder sessions unchanged including one null',oldb['SESSIONS']==newb['SESSIONS']and len(newb['SESSIONS'])==13 and newb['SESSIONS'].count(None)==1)
check('binder D and DRIVER exact',newb['D']==str(D)and newb['DRIVER']==DRIVER)
expectedfixed=copy.deepcopy(oldc['FIXED']);expectedfixed.update(binder=binder_ref,binder_peer=cp['binder_peer'],path_proposal=STATIC[0])
check('capture only three exact FIXED changes',newc['FIXED']==expectedfixed)
check('capture operational path constants exact',newc['D']==str(D)and newc['CAPTURE']==str(E/'persistent-string-promotion-boundary-preparation-source-v10')and newc['ROOT_LAUNCH']==str(E/'persistent-string-promotion-boundary-preparation-root-launch-v11')and newc['ACCEPTANCE_CONTRACT']==str(E/'persistent-string-promotion-boundary-preparation-acceptance-contract-v11.json'))
check('actual acceptance v8 unchanged',newc['ACCEPTANCE']==oldc['ACCEPTANCE']==str(C/'persistent-string-promotion-boundary-preparation-root-actual-acceptance-v8.json'))
stages=[('binder','build_binder',bp,bm,'driver',{DRIVER['path']:DRIVER['sha256']},'driver_root','driver_peer'),('capture','build_capture_builder',cp,cm,'binder',{binder_ref['path']:binder_ref['sha256']},'binder_root','binder_peer')]
for role,api,params,meta,stage,required,rkey,pkey in stages:
 for k in params:
  bad=copy.deepcopy(params);del bad[k];rejects(role+' missing parameter '+k,lambda bad=bad:invoke(api,bad,meta),'closed stage parameters')
 bad=copy.deepcopy(params);bad['extra']=False;rejects(role+' extra parameter',lambda:invoke(api,bad,meta),'closed stage parameters')
 bad=copy.deepcopy(params);bad['schema']='foreign';rejects(role+' foreign schema',lambda:invoke(api,bad,meta),'stage schema/no authority')
 for key in F:
  bad=copy.deepcopy(params);bad[key]=True;rejects(role+' authority '+key,lambda bad=bad:invoke(api,bad,meta),'stage schema/no authority')
 def scenario(label,root_changes=None,peer_changes=None,root_path=None,peer_path=None,contains=None,positive=False):
  rr,pr,mm=reviews(stage,required,meta,root_changes,peer_changes,root_path,peer_path);bad=copy.deepcopy(params);bad[rkey]=rr;bad[pkey]=pr
  if positive:return invoke(api,bad,mm)
  rejects(role+' '+label,lambda:invoke(api,bad,mm),contains)
 scenario('wrong root issuer',root_changes={'issuer':'peer'},contains='explicit root/peer source join')
 scenario('broken root peer join',root_changes={'independent_source_review':{'path':PREFIX+'unrelated-peer.json','sha256':'0'*64}},contains='explicit root/peer source join')
 for side in ('root','peer'):
  for key,value in [('source_review_passed',False),('blocking_findings',['unissued test blocker']),('proof_acceptance',True),('full_port_complete',True),('execution_authorization',True)]:
   scenario('rehash '+side+' '+key,**{side+'_changes':{key:value}},contains='positive source-only clearance')
  scenario('rehash '+side+' required pin omitted',**{side+'_changes':{'checked_files':{}}},contains='complete required concrete source pins')
  wrong={p:'0'*64 for p in required};scenario('rehash '+side+' required pin wrong',**{side+'_changes':{'checked_files':wrong}},contains='complete required concrete source pins')
 for path in T.values():scenario('root aliases generated output '+path,root_path=path)
 scenario('peer aliases output',peer_path=T[role])
 for path in [str(E/'persistent-string-promotion-boundary-preparation-v11/forged.json'),str(E/'persistent-string-promotion-boundary-preparation-root-launch-v11/forged.json'),str(D/'source-resolution-observation-future/review.json')]:scenario('root aliases future '+path,root_path=path,contains='external review/role must not alias')
 for path in ['/tmp/foreign-review.json',str(C)+'/../escape.json',str(C/'secret.env')]:scenario('foreign/noncanonical review '+path,root_path=path,contains='canonical cloud metadata path')
 for path in ['/tmp/foreign-leaf.json',str(C)+'/../escape.json',str(C/'secret.env'),str(E/'persistent-string-promotion-boundary-preparation-v11/leaf.json'),T['capture']]:
  additions=dict(required);additions[path]='0'*64;scenario('foreign/future checked leaf '+path,peer_changes={'checked_files':additions})
 for side in ('root','peer'):
  additions=dict(required);additions[PREFIX+stage+'-'+side+'.json']='0'*64;scenario('self checked leaf '+side,**{side+'_changes':{'checked_files':additions}},contains='clearance excludes self and dependent output')
 # Distinctness is checked before either body is used.
 bad=copy.deepcopy(params);bad[rkey]=bad[pkey];rejects(role+' root equals peer path',lambda:invoke(api,bad,meta),'distinct root and independent source record paths')
 additions=dict(required);additions[params[rkey]['path']]='0'*64;scenario('peer retains root',peer_changes={'checked_files':additions},contains='only root may retain exact peer pin')
 additions=dict(required);additions[params[pkey]['path']]=params[pkey]['sha256'];ok,_=scenario('root retains peer',root_changes={'checked_files':additions},positive=True);check(role+' root may retain exact peer',ok==(bf if role=='binder'else cf))
 additions[params[pkey]['path']]='0'*64;scenario('root retains wrong peer digest',root_changes={'checked_files':additions},contains='only root may retain exact peer pin')
 unread=PREFIX+'unread-claim.json';additions=dict(required);additions[unread]='1'*64
 ok,rep=scenario('consistent unread root claim',root_changes={'checked_files':additions},positive=True)
 check(role+' unread claim neither read nor report-expanded',unread not in rep['checked_source_metadata']and unread not in meta and ok==(bf if role=='binder'else cf))
 first=dict(required);first[unread]='1'*64;second=dict(required);second[unread]='2'*64
 scenario('cross-map conflicting unread claims',root_changes={'checked_files':first},peer_changes={'checked_files':second},contains='conflicting declared clearance pins')
 additions=dict(required);additions[n['FIXED']['freeze']['path']]='0'*64
 scenario('claim conflicts with earlier actual read',root_changes={'checked_files':additions},contains='declaration conflicts with authenticated metadata')
 # Corrupt or remove current required buffers without changing trusted descriptors.
 required_reads=STATIC+[ROOT,PEER,DRIVER,n['FIXED']['freeze'],n['FIXED'][role]]
 if role=='capture':required_reads.append(binder_ref)
 for d in required_reads:
  mm=dict(meta);del mm[d['path']];rejects(role+' omitted authenticated input '+d['path'],lambda mm=mm:invoke(api,params,mm),'required authenticated metadata missing')
  mm=dict(meta);mm[d['path']]=mm[d['path']]+b'\n';rejects(role+' corrupted authenticated input '+d['path'],lambda mm=mm:invoke(api,params,mm),'metadata hash mismatch')
# Nested closed parameter objects are not bypassed by later stages.
bad=copy.deepcopy(bp);bad['driver_parameters']['extra']=False;rejects('binder rejects nested driver parameter pollution',lambda:invoke('build_binder',bad,bm),'closed stage parameters')
bad=copy.deepcopy(cp);bad['binder_parameters']['extra']=False;rejects('capture rejects nested binder parameter pollution',lambda:invoke('build_capture_builder',bad,cm),'closed stage parameters')
# Later read conflicts are exercised via an earlier driver review claim.
for later in ('binder_root','binder_peer'):
 for side in ('root','peer'):
  additions={DRIVER['path']:DRIVER['sha256'],cp[later]['path']:'0'*64}
  rr,pr,mm=reviews('driver',{DRIVER['path']:DRIVER['sha256']},cm,**{side+'_changes':{'checked_files':additions}})
  bad=copy.deepcopy(cp);bad['binder_parameters']['driver_root']=rr;bad['binder_parameters']['driver_peer']=pr
  rejects('later actual '+later+' conflicts with earlier '+side+' declaration',lambda bad=bad,mm=mm:invoke('build_capture_builder',bad,mm),'read conflicts with declared clearance pin')
# Direct helper checks isolate ledger semantics without a filesystem or selection map.
with guard():
 ledger=n['Metadata']({});unread=PREFIX+'isolated-unread.json';ledger.claim(unread,'1'*64)
 check('ledger declaration creates no read or buffers',ledger.checked=={}and ledger.buffers=={}and ledger.declared=={unread:'1'*64})
 ledger.claim(unread,'1'*64);rejects('ledger rejects second hash without reads',lambda:ledger.claim(unread,'2'*64),'conflicting declared clearance pins')
 ledger=n['Metadata'](base);ledger.raw(PEER);rejects('ledger read first then conflicting claim',lambda:ledger.claim(PEER['path'],'0'*64),'declaration conflicts with authenticated metadata')
 ledger=n['Metadata'](base);ledger.claim(PEER['path'],'0'*64);rejects('ledger claim first then conflicting read',lambda:ledger.raw(PEER),'read conflicts with declared clearance pin')
check('all pure builder calls guarded without violation',not guard_hits)
report={'schema':'promotion_v13_binder_capture_scoped_independent_review_v1','selected_source':SRC,'author_manifest':MAN,'author_freeze':FRZ,'scoped_source_review_passed':True,'scope_apis':['build_binder','build_capture_builder'],'excluded_apis':['validate_resolved_declaration'],'blocking_findings':[],'check_count':len(checks),'checks':checks,'semantic_rejection_count':len(negatives),'rejections':negatives,'successful_guarded_API_call_count':calls,'guard_violations':guard_hits,'source_manifest_pin_count_verified':71,'actual_predecessor_inputs':{'static_three':STATIC,'planner_root':ROOT,'planner_peer':PEER,'placed_driver':DRIVER},'source_conservation':conservation,'unissued_fixture_scope':'Driver and binder source review fixtures were positive-shaped test data only, labeled test_fixture_unissued and never placed. Held capture source embeds an unissued binder-peer fixture descriptor and is not an actual capture candidate.','unissued_fixture_record_paths':[PREFIX+s+'-'+k+'.json'for s in ('driver','binder')for k in ('root','peer')],'held_output_buffers_saved':False,'new_static_or_driver_algorithm_recreated':False,'resolved_validator_invoked':False,'generated_sources_executed':False,'provider_or_consumer_executed':False,'filesystem_stat_census_performed':False,'actual_targets_observed_or_written':False,'concrete_binder_clearance_issued':False,'concrete_capture_clearance_issued':False,'observed_offline_analysis_inputs':dict(sorted(reads.items())),'offline_audit_only':True,'source_only':True,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
p=OUT/'review.json';assert not p.exists();b=enc(report);p.write_bytes(b)
print(json.dumps({'review':str(p),'sha256':sha(b),'bytes':len(b),'checks':len(checks),'semantic_rejections':len(negatives),'successful_guarded_API_calls':calls,'guard_violations':len(guard_hits),'source_only':True,'generated_sources_executed':False,'full_port_complete':False},sort_keys=True),flush=True)
