"""Retained JSON metadata with fictional source/archive readers; no payload opened."""
import ast,copy,datetime,hashlib,json,re
from pathlib import Path,PurePosixPath
H=Path(__file__).parent;C=H.parents[2];R=C.parents[1];checked={};checks=[]
def need(v,m):
 if not v:raise ValueError(m)
def same(a,b):return type(a)is type(b) and (a.keys()==b.keys()and all(same(a[k],b[k])for k in a)if type(a)is dict else len(a)==len(b)and all(same(x,y)for x,y in zip(a,b))if type(a)is list else a==b)
def check(name,v):need(v,name);checks.append(name)
def reject(name,f):
 try:f()
 except (ValueError,KeyError,TypeError,AssertionError):checks.append(name)
 else:raise AssertionError('accepted '+name)
def raw(p,h=None):
 p=Path(p);need(p.is_relative_to(C) and p.suffix in ('.json','.py','.md'),'metadata/source-only physical reads')
 b=p.read_bytes();s=hashlib.sha256(b).hexdigest();need(h is None or h==s,'retained metadata/source SHA');checked[str(p)]=s;return b
source=raw(H/'source_migration_v12.draft02.py','520c1f0bd857c175ce05ad1edb3e0018a0fdda50c9745643e4525d815a9fa9b0')
ns={'ROOT':PurePosixPath(str(R)),'CLOUD':PurePosixPath(str(C)),'Path':PurePosixPath,'json':json,'hashlib':hashlib,'re':re,'datetime':datetime,'require':need,'same_json':same}
nodes=[n for n in ast.parse(source).body if isinstance(n,(ast.Assign,ast.FunctionDef,ast.ClassDef))];exec(compile(ast.Module(body=nodes,type_ignores=[]),'<V12 static fictional readers>','exec'),ns)
original_docs={};hashes={}
def metadata(value):
 p,h=value['path'],value['sha256']
 if p not in original_docs:
  original_docs[p]=json.loads(raw(p,h));hashes[p]=h
 need(hashes[p]==h,'single retained metadata identity');return copy.deepcopy(original_docs[p])
for group in ('V11_STATIC_PROVENANCE','V12_STATIC_PROVENANCE'):
 for value in ns[group].values():metadata(value)
for name in ('V12_CANDIDATE_ROOT_ACTUAL','V12_CANDIDATE_PEER_ACTUAL','V12_V7_PLAN','V12_V7_PINS'):metadata(ns[name])
promotion=metadata(ns['V12_STATIC_PROVENANCE']['canonical_promotion']);logical=dict(promotion['checked_files'])
for value in metadata(ns['V10_INCIDENT'])['checked_source_and_failure_records']:logical[value['path']]=value['sha256']
for name in ('V10_MANIFEST','V11_POOL_MANIFEST','V12_POOL_MANIFEST'):
 path=ns[name];b=raw(path);manifest=json.loads(b);original_docs[path]=manifest;hashes[path]=hashlib.sha256(b).hexdigest()
 logical[manifest['archive']['path']]=manifest['archive']['sha256']
 for kind in ('before','after'):
  value={'path':str(Path(path).parent/f'inventory-{kind}.json'),'sha256':manifest[f'inventory_{kind}_sha256']};metadata(value)
logical.update({ns['V11_POOL_BEFORE']:ns['V11_POOL_OLD'],ns['V11_POOL_FAILED_SOURCE']:ns['V11_POOL_OLD'],ns['V10_BEFORE_SOURCE']:ns['V10_OLD_SHA'],ns['V10_FAILED_BUILD_SOURCE']:ns['V10_OLD_SHA']})
history=json.loads(raw(C/'evidence/persistent-string-promotion-generation6-completed-history-prefix-v3/history.json','e7e6c9947258fc5e18eaa69b96161601c90100591c972bf0a95c39936bb50cb5'))
class Memory:
 def __init__(self):self.docs=copy.deepcopy(original_docs);self.files=dict(logical);self.seen=[]
 def json(self,p,h):
  p=str(p)
  if p not in self.docs:self.docs[p]=metadata({'path':p,'sha256':h})
  need(hashes[p]==h,'fixture exact metadata descriptor');self.seen.append(('json',p,h));return copy.deepcopy(self.docs[p])
 def file(self,p,h):
  p=str(p)
  if p not in self.files:
   need(Path(p).is_relative_to(C) and Path(p).suffix in ('.json','.py','.md'),'unknown fictional payload '+p)
   raw(p,h);self.files[p]=h
  need(self.files[p]==h,'fictional logical physical payload digest '+p);self.seen.append(('file',p,h));return h
class BoundOnly:
 def __init__(self):self.inner=Memory()
 def json(self,p,h):return self.inner.json(p,h)
 def bind(self,p,h,retain=True,gate=False):need(retain is False and gate is False,'ordinary nonretained static bind');return self.inner.file(p,h)
for label,reader in [('snapshot',Memory()),('bound-only',BoundOnly())]:
 ns['v12_static_provenance'](reader);seen=reader.seen if label=='snapshot'else reader.inner.seen
 check(label+' current809b unwrapped',('file',ns['V12_POOL_SOURCE'],ns['V12_POOL_NEW'])in seen)
 check(label+' no historical canonical5167 read',('file',ns['V12_POOL_SOURCE'],ns['V12_POOL_OLD'])not in seen)
 check(label+' retained5167 separate',('file',ns['V12_POOL_BEFORE'],ns['V12_POOL_OLD'])in seen)
 pool=ns['v12_pool_provenance'](reader,history)
 check(label+' exact V6 archive provenance',pool['manifest']==ns['V12_STATIC_PROVENANCE']['v6_whole_generation_manifest'])
 oldpool=ns['v12_prior_pool_provenance'](reader,history)
 check(label+' unchanged V11 provenance reached through5167 view',oldpool['manifest']==ns['V11_STATIC_PROVENANCE']['v5_whole_generation_manifest'])
 check(label+' original31b retained source separate',oldpool['before_source']=={'path':ns['V11_POOL_BEFORE'],'sha256':ns['V11_POOL_OLD']})
 check(label+' no physical historical canonical5167 after nested provenance',('file',ns['V12_POOL_SOURCE'],ns['V12_POOL_OLD'])not in seen)
class Bomb:
 def __getattr__(self,n):raise RuntimeError('unexpected reader access '+n)
for key in ns['V12_STATIC_PROVENANCE']:
 old=ns['V12_STATIC_PROVENANCE'][key];ns['V12_STATIC_PROVENANCE'][key]=None
 reject('missing static descriptor refuses before reader '+key,lambda:ns['v12_static_provenance'](Bomb()))
 ns['V12_STATIC_PROVENANCE'][key]=old
def mutation(group,key,value):
 m=Memory();m.docs[ns['V12_STATIC_PROVENANCE'][group]['path']][key]=value;return lambda:ns['v12_static_provenance'](m)
for key in ('canonical_promotion_executed','all_694_v7_current_source_pins_match','retained_and_failed_sources_unchanged','imports_and_statements_and_second_proof_unchanged','only_first_proof_body_changed','shared_lock_held_during_promotion_and_rehash'):
 reject('promotion requires '+key,mutation('canonical_promotion',key,False))
for key in ('compiler_launch_authorized','current_absence_observed','recursive_kernel_audit_performed','whole694_endpoint_accepted','diagnostic_objects_reusable','proof_acceptance','full_port_complete','usable_as_origin'):
 reject('promotion forbids '+key,mutation('canonical_promotion',key,True))
for key,value in [('schema','old'),('issuer','peer'),('physically_checked_current_source_count',693),('physically_checked_current_source_bytes',3010305)]:reject('promotion rejects '+key,mutation('canonical_promotion',key,value))
for key in ('canonical_source','retained_before_source','failed_build_source','candidate_source','root_actual_preservation','root_failure_preservation','root_actual_candidate_review','independent_actual_candidate_review','independent_source_candidate_review','v7_plan','v7_pins','v7_independent_source_review'):
 wrong=dict(promotion[key]);wrong['sha256']='0'*64;reject('promotion rejects changed '+key,mutation('canonical_promotion',key,wrong))
for group,key,value in [('v6_root_preservation_disposition','preserved_by_sessions',[64642]),('v6_root_preservation_disposition','failed_session',73700),('v6_root_preservation_disposition','usable_as_origin',True),('v6_independent_preservation_review','reviewer','root'),('v6_independent_preservation_review','blocking_findings',['bad']),('v6_whole_generation_manifest','source_before_sha256',ns['V12_POOL_NEW']),('v6_whole_generation_manifest','kernel_executed',True),('v6_root_actual_review','per_poll_local_recorded_utc_available',False),('v6_root_actual_review','per_poll_clock_chronology_claimed',False),('v6_root_actual_review','archive_independently_decoded_by_root',True),('v6_source_root_review','source_review_passed',False),('v6_source_peer_review','source_review_passed',False)]:reject(group+' rejects '+key,mutation(group,key,value))
for name in ('V12_CANDIDATE_ROOT_ACTUAL','V12_CANDIDATE_PEER_ACTUAL'):
 for key,value in [('actual_tool_session',42707),('compiler_exit_code',-15),('whole694_endpoint_accepted',True),('usable_as_origin',True),('recursive_kernel_audit_performed',True)]:
  m=Memory();m.docs[ns[name]['path']][key]=value;reject(name+' rejects '+key,lambda m=m:ns['v12_static_provenance'](m))
report={'schema':'promotion_v12_static_source_checks_v1','checks':checks,'check_count':len(checks),'checked_source_metadata':checked,
 'scope':'Finite retained JSON/source bytes only. Canonical/native/source/archive payload paths are fictional exact digest labels. Both public reader interfaces and nested unchanged V11 static/provenance predicates are exercised; no current physical reread, process observation or runtime acceptance.',
 'actual_payload_read':False,'runtime_prepare_performed':False,'compiler_launch_authorized':False,'proof_acceptance':False,'full_port_complete':False}
p=H/'static-fixture-results.json'
with p.open('xb')as f:f.write((json.dumps(report,indent=2,sort_keys=True,allow_nan=False)+'\n').encode())
print(json.dumps({'checks':len(checks),'report_sha256':hashlib.sha256(p.read_bytes()).hexdigest(),'full_port_complete':False},sort_keys=True))
