"""Independent finite source review; all payload readers below are fictional."""
import ast,copy,datetime,hashlib,json,re
from pathlib import Path,PurePosixPath
R=Path('/workspace/conleche-to-hol-rocq');C=R/'verification/cloud';E=C/'evidence';H=E/'persistent-string-promotion-recovery-gate-source-v12/migration';OWN=Path(__file__).parent
checked={};blobs={};checks=[]
def need(v,m):
 if not v:raise ValueError(m)
def check(m,v):need(v,m);checks.append(m)
def same(a,b):return type(a)is type(b)and(a.keys()==b.keys()and all(same(a[k],b[k])for k in a)if type(a)is dict else len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))if type(a)is list else a==b)
def raw(p,h=None):
 p=Path(p);need(p.is_relative_to(C)and p.suffix in('.json','.py','.md')and p.resolve(strict=True)==p,'finite canonical metadata/source path');b=p.read_bytes();d=hashlib.sha256(b).hexdigest();need(h is None or h==d,'metadata/source SHA '+str(p));checked[str(p)]=d;blobs[str(p)]=b;return b
def doc(p,h=None):return json.loads(raw(p,h))
def ref(p):return {'path':str(p),'sha256':checked[str(p)]}
def reject(label,call):
 try:call()
 except(ValueError,KeyError,TypeError,AssertionError):checks.append(label)
 else:raise AssertionError('accepted '+label)
m=doc(H/'component-manifest.json','12b07926239c9ae98b6a7968f0ca573cf427a1d67f47b9c9e26a19e32c14d8b0');f=doc(H/'component-freeze.json','0b89326c6195b638b428c3eabb2619cf2b11eb2d81730df05c85b3cd1ecb52eb')
for p,h in m['files'].items():raw(p,h)
check('frozen88-file metadata/source closure',len(m['files'])==88 and sum(len(blobs[p])for p in m['files'])==52409015==m['total_bytes']and all(len(blobs[p])==m['file_sizes'][p]for p in m['files']))
p=H/'source_migration_v12.draft02.py';s=raw(p,'520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0').decode();o=raw(E/'persistent-string-promotion-recovery-gate-source-v11/source_migration.py','acd8f18fc7a561196bc0b4eec6b6198732d0200230f62afc998695c94ff7417f').decode()
check('freeze selects draft02',f['migration']==m['selected_source']==ref(p)and f['manifest']==ref(H/'component-manifest.json'))
def definitions(text):return {n.name:ast.get_source_segment(text,n)for n in ast.parse(text).body if isinstance(n,(ast.FunctionDef,ast.ClassDef))}
old,new=definitions(o),definitions(s);tree=ast.parse(s)
check('complete acd8 predecessor prefix unchanged',s.startswith(o))
check('all15 predecessor definitions preserved and no duplicates',len(old)==15 and all(new[k]==v for k,v in old.items())and len(new)==sum(isinstance(n,(ast.FunctionDef,ast.ClassDef))for n in tree.body))
added=set(new)-set(old);check('exact9 new definitions',added=={'_v12_verify_current_recipe','_v12_pool_provenance','V12PoolHistoricalSourceView','v12_current_plan','v12_require_activation','v12_pool_provenance','v12_prior_pool_provenance','v12_verify_current_recipe','v12_static_provenance'})
check('exact renamed source selector',new['V12PoolHistoricalSourceView']==old['V11PoolHistoricalSourceView'].replace('V11','V12').replace('v11_','v12_'))
check('exact failed-generation provenance specialization',new['_v12_pool_provenance']==old['_v11_pool_provenance'].replace('V11','V12').replace('v11_','v12_').replace('73700','70628').replace('preservation_v5','preservation_v6').replace('failed V5','failed V6').replace('whole V5','whole V6'))
for n in tree.body:
 if isinstance(n,ast.Assign):ast.literal_eval(n.value)
 else:need(isinstance(n,(ast.FunctionDef,ast.ClassDef))or isinstance(n,ast.Expr)and isinstance(n.value,ast.Constant)and isinstance(n.value.value,str),'only literal module assignments/definitions')
check('no module execution actions',True)
ns={'ROOT':PurePosixPath(str(R)),'CLOUD':PurePosixPath(str(C)),'Path':PurePosixPath,'json':json,'re':re,'hashlib':hashlib,'datetime':datetime,'require':need,'same_json':same}
exec(compile(ast.Module(body=[n for n in tree.body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))],type_ignores=[]),'<frozen pure migration fixtures>','exec'),ns)
docs={p:json.loads(b)for p,b in blobs.items()if p.endswith('.json')};hashes={p:checked[p]for p in docs}
def get(d):need(d['path']in docs and hashes[d['path']]==d['sha256'],'outside finite metadata');return copy.deepcopy(docs[d['path']])
promotion=get(ns['V12_STATIC_PROVENANCE']['canonical_promotion']);labels=dict(promotion['checked_files']);labels.update(hashes)
for d in get(ns['V10_INCIDENT'])['checked_source_and_failure_records']:labels[d['path']]=d['sha256']
for name in('V10_MANIFEST','V11_POOL_MANIFEST','V12_POOL_MANIFEST'):
 a=docs[ns[name]]['archive'];labels[a['path']]=a['sha256']
for path,digest in[(ns['V11_POOL_BEFORE'],ns['V11_POOL_OLD']),(ns['V11_POOL_FAILED_SOURCE'],ns['V11_POOL_OLD']),(ns['V10_BEFORE_SOURCE'],ns['V10_OLD_SHA']),(ns['V10_FAILED_BUILD_SOURCE'],ns['V10_OLD_SHA'])]:labels[path]=digest
class Reader:
 def __init__(self):self.docs=copy.deepcopy(docs);self.files=dict(labels);self.trace=[]
 def json(self,p,h):
  p=str(p);need(p in self.docs and hashes[p]==h,'exact finite metadata descriptor');self.trace.append(('json',p,h));return copy.deepcopy(self.docs[p])
 def file(self,p,h=None):
  p=str(p);need(h is not None and self.files.get(p)==h,'fictional payload mismatch '+p);self.trace.append(('file',p,h));return h
 def bind(self,p,h,retain=True,gate=False):need(gate is False,'ordinary fixture binding');return self.file(p,h)
class Bound:
 def __init__(self):self.memory=Reader()
 def json(self,p,h):return self.memory.json(p,h)
 def bind(self,p,h,retain=True,gate=False):need(retain is False and gate is False,'ordinary nonretained static bind');return self.memory.file(p,h)
history=docs[str(E/'persistent-string-promotion-generation6-completed-history-prefix-v3/history.json')]
check('eight completed static anchors, eleven immutable null anchors',len(ns['V12_STATIC_PROVENANCE'])==8 and all(v is not None for v in ns['V12_STATIC_PROVENANCE'].values())and len(ns['V12_INERT_V7_ANCHORS'])==11 and all(v is None for v in ns['V12_INERT_V7_ANCHORS'].values()))
check('actual184ca4 promotion,5167 predecessor,809b current',ns['V12_STATIC_PROVENANCE']['canonical_promotion']['sha256']=='184ca4eda933c46441de52faee8fa8bf6e6d9a522ab1543ee1b47fa328188f79'and ns['V12_POOL_OLD']==ns['V11_POOL_NEW']=='51671305ba1c9b5ea92a060a8461e0be228f1f1f839b5f25d3ea70dd1f6a564d'and ns['V12_POOL_NEW']=='809b35b51e020483aad9ac3974c2cc761ea264c09a866a567f3e13945f9c0617')
for mode,reader in [('snapshot',Reader()),('bound',Bound())]:
 ns['v12_static_provenance'](reader);newpool=ns['v12_pool_provenance'](reader,history);oldpool=ns['v12_prior_pool_provenance'](reader,history)
 loop={'schema':'persistent_string_promotion_v10_historical_source_provenance_v1','manifest':{'path':ns['V10_MANIFEST'],'sha256':hashes[ns['V10_MANIFEST']]},'archive':{k:docs[ns['V10_MANIFEST']]['archive'][k]for k in('path','sha256')},'before_source':{'path':ns['V10_BEFORE_SOURCE'],'sha256':ns['V10_OLD_SHA']}}
 memory=reader if mode=='snapshot'else reader.memory
 check(mode+' current809b and retained5167 separate',('file',ns['V12_POOL_SOURCE'],ns['V12_POOL_NEW'])in memory.trace and('file',ns['V12_POOL_BEFORE'],ns['V12_POOL_OLD'])in memory.trace and('file',ns['V12_POOL_SOURCE'],ns['V12_POOL_OLD'])not in memory.trace)
 check(mode+' unchanged V11 public provenance through V12 retained view',newpool['manifest']==ns['V12_STATIC_PROVENANCE']['v6_whole_generation_manifest']and oldpool['manifest']==ns['V11_STATIC_PROVENANCE']['v5_whole_generation_manifest'])
 outer=ns['V12PoolHistoricalSourceView'](reader,mode,newpool);middle=ns['V11PoolHistoricalSourceView'](outer,mode,oldpool);inner=ns['V10HistoricalSourceView'](middle,mode,loop)
 for name,view,path,before,digest in[('5167',outer,ns['V12_POOL_SOURCE'],ns['V12_POOL_BEFORE'],ns['V12_POOL_OLD']),('31b',middle,ns['V11_POOL_SOURCE'],ns['V11_POOL_BEFORE'],ns['V11_POOL_OLD']),('Loop5bad',inner,ns['V10_OLD_SOURCE'],ns['V10_BEFORE_SOURCE'],ns['V10_OLD_SHA'])]:
  view.file(path,digest);check(mode+' nested '+name+' selects only retained path',memory.trace[-1]==('file',before,digest));reject(mode+' '+name+' rejects wrong digest',lambda view=view,path=path:view.file(path,'0'*64))
 reject(mode+'5167 view refuses809b alias',lambda:outer.file(ns['V12_POOL_SOURCE'],ns['V12_POOL_NEW']));reject(mode+'5167 view refuses31b alias',lambda:outer.file(ns['V12_POOL_SOURCE'],ns['V11_POOL_OLD']))
 if mode=='snapshot':saved_new,saved_old,saved_loop=newpool,oldpool,loop
class Bomb:
 def __getattr__(self,name):raise RuntimeError('unexpected reader access '+name)
for key in ns['V12_STATIC_PROVENANCE']:
 saved=ns['V12_STATIC_PROVENANCE'][key];ns['V12_STATIC_PROVENANCE'][key]=None;reject('missing '+key+' refuses before reader',lambda:ns['v12_static_provenance'](Bomb()));ns['V12_STATIC_PROVENANCE'][key]=saved
def mutate(group,key,value):
 r=Reader();r.docs[ns['V12_STATIC_PROVENANCE'][group]['path']][key]=value;return r
peer=get(ns['V12_STATIC_PROVENANCE']['v6_source_peer_review']);root=get(ns['V12_STATIC_PROVENANCE']['v6_source_root_review'])
check('actual G6 peer execution_authorization field; root compiler field',peer['execution_authorization']is False and'compiler_launch_authorized'not in peer and root['compiler_launch_authorized']is False)
for group,key in [('v6_source_peer_review','execution_authorization'),('v6_source_root_review','compiler_launch_authorized')]:reject('source authority refuses '+key,lambda group=group,key=key:ns['v12_static_provenance'](mutate(group,key,True)))
for key in('whole694_endpoint_accepted','diagnostic_objects_reusable','usable_as_origin','proof_acceptance','full_port_complete'):reject('promotion refuses '+key,lambda key=key:ns['v12_static_provenance'](mutate('canonical_promotion',key,True)))
for key in('per_poll_local_recorded_utc_available','per_poll_clock_chronology_claimed'):reject('G6 strict timed property '+key,lambda key=key:ns['v12_static_provenance'](mutate('v6_root_actual_review',key,False)))
r=Reader();r.files[ns['V12_POOL_SOURCE']]=ns['V12_POOL_OLD'];reject('unpromoted5167 canonical label refused',lambda:ns['v12_static_provenance'](r))
# New recipe layer only: explicitly mock prior authority, preserving real new code.
r7=get(ns['V12_V7_RECIPE']);old_recovery=get(ns['V12_FROZEN_V11']);r6=get(old_recovery['current_recipe']);r6['python']=get(r6['concrete_recipe'])['python_historical_identity']
base={'resource_contract':r6['resource_contract'],'driver_sha256':r6['producer']['sha256'],'partial_certificate_sha256':r6['baseline_partial_result']['sha256'],'expected_reuse':577,'expected_fresh':117,'independent_sentinel':'preserved'}
for recipe in(r6,r7):
 for key in('producer','baseline_partial_result'):labels[recipe[key]['path']]=recipe[key]['sha256']
 pending=get(recipe['pending_source_substitution'])
 for key in('candidate_source','retained_before_source','repair_freeze'):labels[pending[key]['path']]=pending[key]['sha256']
plan=get(r7['plan']);labels.update({str(R/row['path']):row['sha256']for row in plan['modules'].values()})
saved=ns['v11_verify_current_recipe']
def prior_authority(reader,recovery,historical,loop,pool):
 need(recovery==old_recovery,'exact frozen V11 recovery');reader.file(ns['V11_POOL_SOURCE'],ns['V11_POOL_NEW']);return copy.deepcopy(base),copy.deepcopy(r6)
ns['v11_verify_current_recipe']=prior_authority
recovery={'schema':'persistent_string_promotion_recovery_source_plan_v12','recipe':ns['V12_V7_RECIPE'],'current_recipe':ns['V12_V7_RECIPE'],'command_argv':r7['command_argv'],'resource_contract':r7['resource_contract']}
def core(reader=None,record=None):return ns['v12_verify_current_recipe'](reader or Reader(),record or recovery,copy.deepcopy(base),saved_loop,saved_old,saved_new)
r=Reader();current,recipe=core(r)
check('public new recipe reaches V7 and preserves predecessor',recipe['plan']==r7['plan']and current['independent_sentinel']=='preserved')
check('all694 current source requests unwrapped',all(('file',str(R/row['path']),row['sha256'])in r.trace for row in plan['modules'].values())and('file',ns['V12_POOL_SOURCE'],ns['V12_POOL_OLD'])not in r.trace)
check('current809b and historical retained5167 both checked distinctly',('file',ns['V12_POOL_SOURCE'],ns['V12_POOL_NEW'])in r.trace and('file',ns['V12_POOL_BEFORE'],ns['V12_POOL_OLD'])in r.trace)
bad=dict(recovery,schema='persistent_string_promotion_recovery_source_plan_v11');reject('old recovery schema refused',lambda:core(record=bad))
for key,value in [('failed_v6_generation_reusable_or_accepted',True),('actual_anchors',{**ns['V12_INERT_V7_ANCHORS'],'fresh_one_shot_gate':{'path':'/fictional/gate','sha256':'0'*64}})]:
 r=Reader();r.docs[ns['V12_V7_RECIPE']['path']][key]=value;reject('inert recipe refuses '+key,lambda r=r:core(r))
r=Reader();r.docs[r7['reuse_derivation']['path']]['failed_v6_artifacts_reusable']=True;reject('failed V6 artifacts remain unusable',lambda:core(r));ns['v11_verify_current_recipe']=saved
raw(__file__)
report={'schema':'promotion_v12_migration_independent_component_review_v1','recorded_utc':datetime.datetime.now(datetime.timezone.utc).isoformat(),'reviewer':'held_draft_independent','selected_source':ref(p),'author_manifest':ref(H/'component-manifest.json'),'author_freeze':ref(H/'component-freeze.json'),'source_review_passed':True,'blocking_findings':[],'unchanged_predecessor_definitions':15,'added_definitions':sorted(added),'check_count':len(checks),'checks':checks,'checked_files':dict(sorted(checked.items())),'scope':'Exact source/prefix and finite retained metadata closure; own public file/bind-reader fixtures, nested5167/31b/Loop selectors, fail-closed authority/digest checks and694 current source requests. Payloads are fictional labels. The Loop selector uses a constructed provenance descriptor; the unchanged old V10 full provenance predicate is not replayed. Prior recipe authority is explicitly mocked only for the isolated new recipe layer. No production runtime, native/source/archive payload read, process scan, origin replay or combined helper/guard/outer/MAT clearance.','physical_input_payloads_read':False,'archive_decoded':False,'actual_source_recheck_performed':False,'runtime_admission':False,'execution_authorization':False,'proof_acceptance':False,'full_port_complete':False}
with(OWN/'review.json').open('x')as stream:json.dump(report,stream,sort_keys=True,indent=2);stream.write('\n')
raw(OWN/'review.json');print(json.dumps({'status':'passed','review':ref(OWN/'review.json'),'checks':len(checks),'checked_files':len(checked),'full_port_complete':False},sort_keys=True))
